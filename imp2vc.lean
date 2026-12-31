/-!
# Verified Verification Condition Generation in Lean 4 (`imp2vc.lean`)

A single-file, zero-dependency verified Verification Condition Generator (VCG) for
IMP in Lean 4 — the Lean counterpart to `imp2vc2smt`, except the verifier itself
is proved sound against big-step operational semantics and discharges obligations
directly inside Lean's kernel using Lean 4's built-in `grind` (no external SMT
solver needed).

1. **Language & Semantics** — `AExp`, `BExp`, `Com`, annotated `ACom` + `erase`,
   big-step `CEval`, semantic `HoareValid`, and a fuel-based interpreter `run`.
2. **Embedded Syntax** — lightweight `imp { ... }` macros.
3. **Verified VCG & Tactic** — `wp`, `vc`, soundness (`wp_vc_sound`, `vcgen_sound`),
   and a one-line `verify_imp` tactic backed by `grind`.
4. **Examples** — `hoareEx` (cf. `hoare.dfy`), `max`, Gauss's `sumUpTo` (cf. `sum.dfy`),
   repeated-subtraction `intDiv` (one-liners), and `factorial` (cf. `factorial.dfy`,
   showing Lean's interactive fallback when a spec uses a recursive function).
-/

namespace Imp2VC

/-! ## 1. Language & Operational Semantics -/

abbrev Var := String
abbrev State := Var → Int
abbrev Assertion := State → Prop

def State.update (st : State) (x : Var) (v : Int) : State :=
  fun y => if x == y then v else st y

@[simp] theorem State.update_eq (st : State) (x : Var) (v : Int) :
    (st.update x v) x = v := by
  simp [State.update]

@[simp] theorem State.update_ne (st : State) {x y : Var} (v : Int) (h : x ≠ y) :
    (st.update x v) y = st y := by
  simp [State.update, h]

inductive AExp where
  | num : Int → AExp
  | var : Var → AExp
  | add : AExp → AExp → AExp
  | sub : AExp → AExp → AExp
  | mul : AExp → AExp → AExp
  | div : AExp → AExp → AExp
  deriving Repr, DecidableEq

inductive BExp where
  | btrue : BExp
  | bfalse : BExp
  | eq : AExp → AExp → BExp
  | neq : AExp → AExp → BExp
  | lt : AExp → AExp → BExp
  | le : AExp → AExp → BExp
  | not : BExp → BExp
  | and : BExp → BExp → BExp
  deriving Repr, DecidableEq

def aeval (st : State) : AExp → Int
  | .num n => n
  | .var x => st x
  | .add a₁ a₂ => aeval st a₁ + aeval st a₂
  | .sub a₁ a₂ => aeval st a₁ - aeval st a₂
  | .mul a₁ a₂ => aeval st a₁ * aeval st a₂
  | .div a₁ a₂ => Int.fdiv (aeval st a₁) (aeval st a₂)

def beval (st : State) : BExp → Bool
  | .btrue => true
  | .bfalse => false
  | .eq a₁ a₂ => decide (aeval st a₁ = aeval st a₂)
  | .neq a₁ a₂ => decide (aeval st a₁ ≠ aeval st a₂)
  | .lt a₁ a₂ => decide (aeval st a₁ < aeval st a₂)
  | .le a₁ a₂ => decide (aeval st a₁ ≤ aeval st a₂)
  | .not b => !(beval st b)
  | .and b₁ b₂ => beval st b₁ && beval st b₂

def bprop (st : State) : BExp → Prop
  | .btrue => True
  | .bfalse => False
  | .eq a₁ a₂ => aeval st a₁ = aeval st a₂
  | .neq a₁ a₂ => aeval st a₁ ≠ aeval st a₂
  | .lt a₁ a₂ => aeval st a₁ < aeval st a₂
  | .le a₁ a₂ => aeval st a₁ ≤ aeval st a₂
  | .not b => ¬ bprop st b
  | .and b₁ b₂ => bprop st b₁ ∧ bprop st b₂

theorem beval_eq_true_iff (st : State) (b : BExp) :
    beval st b = true ↔ bprop st b := by
  induction b with
  | btrue => simp [beval, bprop]
  | bfalse => simp [beval, bprop]
  | eq _ _ => simp [beval, bprop]
  | neq _ _ => simp [beval, bprop]
  | lt _ _ => simp [beval, bprop]
  | le _ _ => simp [beval, bprop]
  | not _ ih => simp [beval, bprop, ← ih]
  | and _ _ ih₁ ih₂ => simp [beval, bprop, ih₁, ih₂]

theorem beval_eq_false_iff (st : State) (b : BExp) :
    beval st b = false ↔ ¬ bprop st b := by
  rw [← beval_eq_true_iff]
  cases beval st b <;> simp

/-- Unannotated runtime commands. -/
inductive Com where
  | skip : Com
  | asg : Var → AExp → Com
  | seq : Com → Com → Com
  | ite : BExp → Com → Com → Com
  | while : BExp → Com → Com
  deriving Repr, DecidableEq

/-- Annotated commands: each `while` carries a loop invariant. -/
inductive ACom where
  | skip : ACom
  | asg : Var → AExp → ACom
  | seq : ACom → ACom → ACom
  | ite : BExp → ACom → ACom → ACom
  | while : BExp → (inv : Assertion) → ACom → ACom

/-- Erase annotations to obtain the runtime program. -/
def erase : ACom → Com
  | .skip => .skip
  | .asg x a => .asg x a
  | .seq c₁ c₂ => .seq (erase c₁) (erase c₂)
  | .ite b c₁ c₂ => .ite b (erase c₁) (erase c₂)
  | .while b _ c => .while b (erase c)

/-- Big-step operational semantics `⟨c, st⟩ ⇓ st'`. -/
inductive CEval : Com → State → State → Prop where
  | skip (st : State) : CEval .skip st st
  | asg (x : Var) (a : AExp) (st : State) :
      CEval (.asg x a) st (st.update x (aeval st a))
  | seq {c₁ c₂ : Com} {st st' st'' : State} :
      CEval c₁ st st' → CEval c₂ st' st'' → CEval (.seq c₁ c₂) st st''
  | iteTrue {b : BExp} {c₁ c₂ : Com} {st st' : State} :
      beval st b = true → CEval c₁ st st' → CEval (.ite b c₁ c₂) st st'
  | iteFalse {b : BExp} {c₁ c₂ : Com} {st st' : State} :
      beval st b = false → CEval c₂ st st' → CEval (.ite b c₁ c₂) st st'
  | whileFalse {b : BExp} {c : Com} {st : State} :
      beval st b = false → CEval (.while b c) st st
  | whileTrue {b : BExp} {c : Com} {st st' st'' : State} :
      beval st b = true → CEval c st st' → CEval (.while b c) st' st'' →
      CEval (.while b c) st st''

/-- Semantic partial-correctness Hoare triple `{P} c {Q}`. -/
def HoareValid (P : Assertion) (c : Com) (Q : Assertion) : Prop :=
  ∀ st st', CEval c st st' → P st → Q st'

/-- Fuel-based executable interpreter. -/
def run : Nat → Com → State → Option State
  | 0, _, _ => none
  | _ + 1, .skip, st => some st
  | _ + 1, .asg x a, st => some (st.update x (aeval st a))
  | d + 1, .seq c₁ c₂, st => (run d c₁ st).bind (run d c₂)
  | d + 1, .ite b c₁ c₂, st => if beval st b then run d c₁ st else run d c₂ st
  | d + 1, .while b c, st =>
      if beval st b then (run d c st).bind (run d (.while b c)) else some st

def mkState (bindings : List (Var × Int)) : State :=
  bindings.foldl (fun st (x, v) => st.update x v) (fun _ => 0)

/-! ## 2. Embedded Imperative Syntax (`imp { ... }`) -/

declare_syntax_cat imp_aexp
declare_syntax_cat imp_bexp
declare_syntax_cat imp_acom

syntax num : imp_aexp
syntax str : imp_aexp
syntax "(" imp_aexp ")" : imp_aexp
syntax:65 imp_aexp:65 " + " imp_aexp:66 : imp_aexp
syntax:65 imp_aexp:65 " - " imp_aexp:66 : imp_aexp
syntax:70 imp_aexp:70 " * " imp_aexp:71 : imp_aexp
syntax:70 imp_aexp:70 " / " imp_aexp:71 : imp_aexp

syntax "btrue" : imp_bexp
syntax "bfalse" : imp_bexp
syntax "(" imp_bexp ")" : imp_bexp
syntax imp_aexp " == " imp_aexp : imp_bexp
syntax imp_aexp " != " imp_aexp : imp_bexp
syntax imp_aexp " < " imp_aexp : imp_bexp
syntax imp_aexp " <= " imp_aexp : imp_bexp
syntax:40 "!" imp_bexp:40 : imp_bexp
syntax:35 imp_bexp:35 " && " imp_bexp:36 : imp_bexp

syntax "nop" : imp_acom
syntax str " := " imp_aexp : imp_acom
syntax:20 imp_acom:21 " ; " imp_acom:20 : imp_acom
syntax "if " imp_bexp " then " imp_acom " else " imp_acom " fi" : imp_acom
syntax "while " imp_bexp " invariant " term:arg " do " imp_acom " done" : imp_acom
syntax "(" imp_acom ")" : imp_acom

syntax "imp_aexp%" imp_aexp : term
syntax "imp_bexp%" imp_bexp : term
syntax "imp" "{" imp_acom "}" : term

macro_rules
  | `(imp_aexp% $n:num) => `(AExp.num $n)
  | `(imp_aexp% $x:str) => `(AExp.var $x)
  | `(imp_aexp% ($a:imp_aexp)) => `(imp_aexp% $a)
  | `(imp_aexp% $a₁ + $a₂) => `(AExp.add (imp_aexp% $a₁) (imp_aexp% $a₂))
  | `(imp_aexp% $a₁ - $a₂) => `(AExp.sub (imp_aexp% $a₁) (imp_aexp% $a₂))
  | `(imp_aexp% $a₁ * $a₂) => `(AExp.mul (imp_aexp% $a₁) (imp_aexp% $a₂))
  | `(imp_aexp% $a₁ / $a₂) => `(AExp.div (imp_aexp% $a₁) (imp_aexp% $a₂))

macro_rules
  | `(imp_bexp% btrue) => `(BExp.btrue)
  | `(imp_bexp% bfalse) => `(BExp.bfalse)
  | `(imp_bexp% ($b:imp_bexp)) => `(imp_bexp% $b)
  | `(imp_bexp% $a₁:imp_aexp == $a₂:imp_aexp) => `(BExp.eq (imp_aexp% $a₁) (imp_aexp% $a₂))
  | `(imp_bexp% $a₁:imp_aexp != $a₂:imp_aexp) => `(BExp.neq (imp_aexp% $a₁) (imp_aexp% $a₂))
  | `(imp_bexp% $a₁:imp_aexp < $a₂:imp_aexp) => `(BExp.lt (imp_aexp% $a₁) (imp_aexp% $a₂))
  | `(imp_bexp% $a₁:imp_aexp <= $a₂:imp_aexp) => `(BExp.le (imp_aexp% $a₁) (imp_aexp% $a₂))
  | `(imp_bexp% !$b) => `(BExp.not (imp_bexp% $b))
  | `(imp_bexp% $b₁ && $b₂) => `(BExp.and (imp_bexp% $b₁) (imp_bexp% $b₂))

macro_rules
  | `(imp { nop }) => `(ACom.skip)
  | `(imp { $x:str := $a:imp_aexp }) => `(ACom.asg $x (imp_aexp% $a))
  | `(imp { $c₁:imp_acom ; $c₂:imp_acom }) => `(ACom.seq (imp { $c₁ }) (imp { $c₂ }))
  | `(imp { if $b:imp_bexp then $c₁:imp_acom else $c₂:imp_acom fi }) =>
      `(ACom.ite (imp_bexp% $b) (imp { $c₁ }) (imp { $c₂ }))
  | `(imp { while $b:imp_bexp invariant $inv:term do $c:imp_acom done }) =>
      `(ACom.while (imp_bexp% $b) $inv (imp { $c }))
  | `(imp { ($c:imp_acom) }) => `(imp { $c })

/-! ## 3. Verified Verification Condition Generator (VCG) -/

def assnSub (x : Var) (a : AExp) (Q : Assertion) : Assertion :=
  fun st => Q (st.update x (aeval st a))

/-- Weakest precondition (using programmer-supplied loop invariants). -/
@[simp] def wp : ACom → Assertion → Assertion
  | .skip, Q => Q
  | .asg x a, Q => assnSub x a Q
  | .seq c₁ c₂, Q => wp c₁ (wp c₂ Q)
  | .ite b c₁ c₂, Q => fun st =>
      (bprop st b → wp c₁ Q st) ∧ (¬ bprop st b → wp c₂ Q st)
  | .while _ I _, _ => I

/-- Side verification conditions justifying all loop invariants. -/
@[simp] def vc : ACom → Assertion → Prop
  | .skip, _ => True
  | .asg _ _, _ => True
  | .seq c₁ c₂, Q => vc c₁ (wp c₂ Q) ∧ vc c₂ Q
  | .ite _ c₁ c₂, Q => vc c₁ Q ∧ vc c₂ Q
  | .while b I body, Q =>
      (∀ st, I st → bprop st b → wp body I st) ∧
      vc body I ∧
      (∀ st, I st → ¬ bprop st b → Q st)

/-- Complete verification condition for `{P} c {Q}`. -/
@[simp] def verifyCond (P : Assertion) (c : ACom) (Q : Assertion) : Prop :=
  (∀ st, P st → wp c Q st) ∧ vc c Q

theorem wp_vc_sound (c : ACom) (Q : Assertion) (hvc : vc c Q) :
    HoareValid (wp c Q) (erase c) Q := by
  induction c generalizing Q with
  | skip =>
    intro _ _ hev hwp; cases hev; exact hwp
  | asg x a =>
    intro _ _ hev hwp; cases hev; exact hwp
  | seq c₁ c₂ ih₁ ih₂ =>
    rcases hvc with ⟨hvc₁, hvc₂⟩
    intro _ _ hev hwp
    cases hev with
    | seq h₁ h₂ => exact ih₂ Q hvc₂ _ _ h₂ (ih₁ (wp c₂ Q) hvc₁ _ _ h₁ hwp)
  | ite b c₁ c₂ ih₁ ih₂ =>
    rcases hvc with ⟨hvc₁, hvc₂⟩
    intro st _ hev ⟨ht, hf⟩
    cases hev with
    | iteTrue hb h₁ => exact ih₁ Q hvc₁ _ _ h₁ (ht ((beval_eq_true_iff st b).mp hb))
    | iteFalse hb h₂ => exact ih₂ Q hvc₂ _ _ h₂ (hf ((beval_eq_false_iff st b).mp hb))
  | «while» b I body ih =>
    rcases hvc with ⟨hpres, hvcBody, hexit⟩
    intro st st' hev hI
    simp only [erase] at hev
    generalize hc : Com.while b (erase body) = w at hev
    induction hev with
    | whileFalse hb =>
      cases hc
      exact hexit _ hI ((beval_eq_false_iff _ b).mp hb)
    | whileTrue hb hbody _ _ ihw =>
      cases hc
      exact ihw (ih I hvcBody _ _ hbody (hpres _ hI ((beval_eq_true_iff _ b).mp hb))) rfl
    | skip | asg | seq | iteTrue | iteFalse =>
      cases hc

theorem vcgen_sound {P Q : Assertion} {c : ACom}
    (h : verifyCond P c Q) : HoareValid P (erase c) Q := by
  rcases h with ⟨hpre, hvc⟩
  intro st st' hev hP
  exact wp_vc_sound c Q hvc st st' hev (hpre st hP)

macro "verify_imp" : tactic =>
  `(tactic| (apply vcgen_sound; simp only [verifyCond, wp, vc, assnSub, aeval, bprop,
      State.update, beq_iff_eq, String.reduceEq, ↓reduceIte, true_and, and_true]; try grind))

macro "verify_imp" "[" defs:ident,* "]" : tactic =>
  `(tactic| (unfold $defs:ident*; verify_imp))

/-! ## 4. Examples -/

/-- The `hoare.dfy` lecture example (`baz == -2 * bar`). -/
def hoareEx : ACom := imp {
  "foo" := 0 ;
  "baz" := 0 ;
  while "foo" != "bar" invariant (fun st => st "baz" = -2 * st "foo") do
    "baz" := "baz" - 2 ;
    "foo" := "foo" + 1
  done
}

theorem hoareEx_correct :
    HoareValid
      (fun _ => True)
      (erase hoareEx)
      (fun st => st "baz" = -2 * st "bar") := by
  verify_imp [hoareEx]

#guard (run 50 (erase hoareEx) (mkState [("bar", 5)])).map (· "baz") == some (-10)

/-- Max of two integers (one-line verification). -/
def maxProg : ACom := imp {
  if "x" < "y" then
    "m" := "y"
  else
    "m" := "x"
  fi
}

theorem max_correct (x y : Int) :
    HoareValid
      (fun st => st "x" = x ∧ st "y" = y)
      (erase maxProg)
      (fun st => (st "m" = x ∨ st "m" = y) ∧ x ≤ st "m" ∧ y ≤ st "m") := by
  verify_imp [maxProg]

/-- Gauss's sum `1 + 2 + ... + n = n*(n+1)/2` (cf. `sum.dfy`; nonlinear arithmetic, one-liner). -/
def sumInv (n : Int) : Assertion :=
  fun st => 0 ≤ st "i" ∧ st "i" ≤ n ∧ st "n" = n ∧ 2 * st "r" = st "i" * (st "i" + 1)

def sumUpTo (n : Int) : ACom := imp {
  "i" := 0 ;
  "r" := 0 ;
  while "i" < "n" invariant (sumInv n) do
    "i" := "i" + 1 ;
    "r" := "r" + "i"
  done
}

theorem sumUpTo_correct (n : Int) (hn : n ≥ 0) :
    HoareValid
      (fun st => st "n" = n)
      (erase (sumUpTo n))
      (fun st => 2 * st "r" = n * (n + 1)) := by
  verify_imp [sumUpTo, sumInv]

#guard (run 50 (erase (sumUpTo 10)) (mkState [("n", 10)])).map (· "r") == some 55

/-- Integer division by repeated subtraction.
    Notice partial correctness doesn't need `b > 0` (if `b ≤ 0`, the loop diverges). -/
def divInv (a b : Int) : Assertion :=
  fun st => st "b" = b ∧ 0 ≤ st "r" ∧ a = st "q" * b + st "r"

def intDiv (a b : Int) : ACom := imp {
  "q" := 0 ;
  "r" := "a" ;
  while "b" <= "r" invariant (divInv a b) do
    "r" := "r" - "b" ;
    "q" := "q" + 1
  done
}

theorem intDiv_correct (a b : Int) (ha : a ≥ 0) :
    HoareValid
      (fun st => st "a" = a ∧ st "b" = b)
      (erase (intDiv a b))
      (fun st => a = st "q" * b + st "r" ∧ 0 ≤ st "r" ∧ st "r" < b) := by
  verify_imp [intDiv, divInv]

#guard (run 50 (erase (intDiv 17 5)) (mkState [("a", 17), ("b", 5)])).map (fun s => (s "q", s "r")) == some (3, 2)

/-- Factorial (cf. `factorial.dfy`): when a spec uses a recursive Lean function,
    `verify_imp` strips away all imperative syntax and hands back clean math goals. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def factInv (n : Nat) : Assertion :=
  fun st => ∃ k : Nat, k ≤ n ∧ st "i" = (k : Int) ∧ st "n" = (n : Int) ∧ st "r" = (fact k : Int)

def factorialProg (n : Nat) : ACom := imp {
  "i" := 0 ;
  "r" := 1 ;
  while "i" != "n" invariant (factInv n) do
    "i" := "i" + 1 ;
    "r" := "r" * "i"
  done
}

theorem factorial_correct (n : Nat) :
    HoareValid
      (fun st => st "n" = (n : Int))
      (erase (factorialProg n))
      (fun st => st "r" = (fact n : Int)) := by
  verify_imp [factorialProg, factInv]
  refine ⟨?_, ?_, ?_⟩
  · intro st hn
    exact ⟨0, Nat.zero_le n, rfl, hn, rfl⟩
  · intro st ⟨k, hle, hi, hn, hr⟩ hne
    refine ⟨k + 1, by omega, by omega, hn, ?_⟩
    rw [hr, hi]
    simp only [fact]
    push_cast
    grind
  · intro st ⟨k, hle, hi, hn, hr⟩ hdone
    have : k = n := by omega
    subst this
    exact hr

#guard (run 50 (erase (factorialProg 5)) (mkState [("n", 5)])).map (· "r") == some 120

end Imp2VC
