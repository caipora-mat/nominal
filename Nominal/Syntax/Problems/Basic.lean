import Nominal.Syntax.Terms
import Nominal.Syntax.AlphaEquiv
import Nominal.Syntax.Substitution.Basic

/-!
# Constraint problems

A constraint is a freshness question `a #? t` or an α-equivalence question `s ≈α? t`, and a
problem is a list of constraints. A context `Γ` entails a problem when every constraint holds
under `Γ` (`Problem.Entails`).

## Main definitions

* `Constraint`, `Problem`, and the action `applySubst` of a substitution on them.
* `simplifyFresh`, `simplifyAlpha`, `simplify`: reduce a problem to freshness constraints
  `a #? X` on metavariables, or return `none` when some constraint cannot hold.
-/

namespace Nominal

open Core

variable {F X 𝔸 : Type*} [DecidableEq F] [DecidableEq X] [Name 𝔸]

/-- A constraint is either a freshness question `a #? t` or an alpha-equivalence question `s ≈α? t`. -/
inductive Constraint (F X 𝔸 : Type*) [DecidableEq F] [DecidableEq X] [Name 𝔸] where
  | fresh : 𝔸 → ntm F X 𝔸 → Constraint F X 𝔸
  | alpha : ntm F X 𝔸 → ntm F X 𝔸 → Constraint F X 𝔸

/-- A constraint problem is a list of constraints. -/
abbrev Problem (F X 𝔸 : Type*) [DecidableEq F] [DecidableEq X] [Name 𝔸] :=
  List (Constraint F X 𝔸)

def Constraint.applySubst (c : Constraint F X 𝔸) (σ : Subst F X 𝔸) : Constraint F X 𝔸 :=
  match c with
  | .fresh a t => .fresh a (t.subst σ)
  | .alpha s t => .alpha (s.subst σ) (t.subst σ)

def Problem.applySubst (P : Problem F X 𝔸) (σ : Subst F X 𝔸) : Problem F X 𝔸 :=
  P.map fun c => c.applySubst σ

mutual
  /-- Simplify `a # t` to a list of reduced constraints. -/
  def simplifyFresh (a : 𝔸) : ntm F X 𝔸 → Option (Problem F X 𝔸)
    | .atm b     => if a = b then none else some []
    | .abs b t   => if a = b then some [] else simplifyFresh a t
    | .mvar π x  => some [.fresh (LPerm.apply π.reverse a) (.mvar [] x)]
    | .fapp _ ts => simplifyFreshList a ts

  def simplifyFreshList (a : 𝔸) : List (ntm F X 𝔸) → Option (Problem F X 𝔸)
    | []      => some []
    | t :: ts =>
      match simplifyFresh a t, simplifyFreshList a ts with
      | some cs₁, some cs₂ => some (cs₁ ++ cs₂)
      | _, _               => none
end

mutual
  /-- Simplify `s ≈α t` to a list of reduced constraints. -/
  def simplifyAlpha : ntm F X 𝔸 → ntm F X 𝔸 → Option (Problem F X 𝔸)
    | .atm a, .atm b =>
        if a = b then some [] else none
    | .mvar π x, .mvar π' y =>
        if x = y then some ((dsList π π').map fun n => .fresh n (.mvar [] x))
        else none
    | .fapp f ls, .fapp g ss =>
        if f = g then simplifyAlphaList ls ss else none
    | .abs a l, .abs b s =>
        if a = b then simplifyAlpha l s
        else
          match simplifyAlpha (l.permute [(b, a)]) s, simplifyFresh b l with
          | some cs₁, some cs₂ => some (cs₁ ++ cs₂)
          | _, _               => none
    | _, _ => none

  def simplifyAlphaList : List (ntm F X 𝔸) → List (ntm F X 𝔸) → Option (Problem F X 𝔸)
    | [], []         => some []
    | l :: ls, s :: ss =>
      match simplifyAlpha l s, simplifyAlphaList ls ss with
      | some cs₁, some cs₂ => some (cs₁ ++ cs₂)
      | _, _               => none
    | _, _ => none
end

/-- Simplify each constraint to reduced form; `none` if any is inconsistent. -/
def simplify : Problem F X 𝔸 → Option (Problem F X 𝔸)
  | []                 => some []
  | .fresh a t :: rest =>
    match simplifyFresh a t, simplify rest with
    | some cs₁, some cs₂ => some (cs₁ ++ cs₂)
    | _, _               => none
  | .alpha s t :: rest =>
    match simplifyAlpha s t, simplify rest with
    | some cs₁, some cs₂ => some (cs₁ ++ cs₂)
    | _, _               => none

/-- A context entails a constraint when the constraint is satisfied. -/
def Constraint.Entails (Γ : Context 𝔸 X) : Constraint F X 𝔸 → Bool
  | .fresh a t => Nominal.fresh Γ a t
  | .alpha s t => Nominal.alphaEquiv Γ s t

/-- A context entails a problem when it entails every constraint. -/
def Problem.Entails (Γ : Context 𝔸 X) (P : Problem F X 𝔸) : Prop :=
  ∀ c ∈ P, c.Entails Γ

lemma Problem.Entails.nil {Γ : Context 𝔸 X} : Problem.Entails Γ ([] : Problem F X 𝔸) := by
  intro c hc; cases hc

lemma Problem.entails_append_iff {Γ : Context 𝔸 X} {P Q : Problem F X 𝔸} :
    Problem.Entails Γ (P ++ Q) ↔ Problem.Entails Γ P ∧ Problem.Entails Γ Q := by
  constructor
  · intro h
    refine ⟨fun c hc => h c (List.mem_append.mpr (Or.inl hc)),
            fun c hc => h c (List.mem_append.mpr (Or.inr hc))⟩
  · rintro ⟨h1, h2⟩ c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h1 c hc
    · exact h2 c hc

/-- `Problem.Entails` on a cons. -/
lemma Problem.entails_cons {Γ : Context 𝔸 X} {c : Constraint F X 𝔸}
    {P : Problem F X 𝔸} :
    Problem.Entails Γ (c :: P) ↔ c.Entails Γ ∧ Problem.Entails Γ P := by
  constructor
  · intro h
    refine ⟨h c List.mem_cons_self, fun c' hc' => h c' (List.mem_cons_of_mem _ hc')⟩
  · rintro ⟨hc, hP⟩ c' hc'
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hc
    · exact hP c' hc'

end Nominal
