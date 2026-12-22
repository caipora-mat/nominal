import Nominal.Syntax.AlphaEquiv
import Nominal.Syntax.Derivation

/-!
# Proof API for the freshness and α-equivalence judgments

Freshness `Γ ⊢ a # t` and α-equivalence `Γ ⊢ s ≈α t` are `Bool`-valued functions (`fresh`,
`alphaEquiv`); a hypothesis or goal about them reads `(Γ ⊢ a # t) = true`. This file collects
the lemmas needed to work with them without unfolding their definitions.

## Main results

* Rule lemmas, one per inference rule, in `iff` form and tagged `@[simp]`:
  `fresh_atm_iff`, `fresh_mvar_iff`, `fresh_fapp_iff`, `fresh_abs_iff`,
  `alphaEquiv_atm_iff`, `alphaEquiv_mvar_iff`, `alphaEquiv_fapp_iff`,
  `alphaEquiv_abs_self_iff`, `alphaEquiv_abs_ne_iff`, and `= false` lemmas for terms with
  different head constructors.

## Implementation notes

This file is imported only by the root `Nominal.Syntax`, never by the files that prove the
properties of the judgments, so its `@[simp]` lemmas do not change the behaviour of `simp`
in those proofs.
-/

namespace Nominal

open Core

variable {F X 𝔸 : Type*} [DecidableEq F] [DecidableEq X] [Name 𝔸]

/-! ### Freshness rules -/

/-- (#atom) -/
@[simp] lemma fresh_atm_iff (Γ : Context 𝔸 X) (a b : 𝔸) :
    (Γ ⊢ a # ntm.atm (F := F) b) = true ↔ a ≠ b := by
  simp [fresh]

/-- (#var) -/
@[simp] lemma fresh_mvar_iff (Γ : Context 𝔸 X) (a : 𝔸) (π : LPerm 𝔸) (x : X) :
    (Γ ⊢ a # ntm.mvar (F := F) π x) = true ↔ (LPermApply π.reverse a, x) ∈ Γ := by
  simp [fresh]

/-- `freshList` checks freshness for every element of the list. -/
@[simp] lemma freshList_iff (Γ : Context 𝔸 X) (a : 𝔸) (ts : List (ntm F X 𝔸)) :
    freshList Γ a ts = true ↔ ∀ t ∈ ts, (Γ ⊢ a # t) = true := by
  induction ts with
  | nil => simp [freshList]
  | cons t ts ih => simp [freshList, ih]

/-- (#app) -/
@[simp] lemma fresh_fapp_iff (Γ : Context 𝔸 X) (a : 𝔸) (f : F) (ts : List (ntm F X 𝔸)) :
    (Γ ⊢ a # ntm.fapp f ts) = true ↔ ∀ t ∈ ts, (Γ ⊢ a # t) = true := by
  simp [fresh]

/-- (#abs1) and (#abs2) -/
@[simp] lemma fresh_abs_iff (Γ : Context 𝔸 X) (a b : 𝔸) (t : ntm F X 𝔸) :
    (Γ ⊢ a # ntm.abs b t) = true ↔ a = b ∨ (Γ ⊢ a # t) = true := by
  simp [fresh]

/-! ### α-equivalence rules -/

/-- (eq-atom) -/
@[simp] lemma alphaEquiv_atm_iff (Γ : Context 𝔸 X) (a b : 𝔸) :
    (Γ ⊢ ntm.atm (F := F) a ≈α ntm.atm b) = true ↔ a = b := by
  simp [alphaEquiv]

/-- (eq-var) -/
@[simp] lemma alphaEquiv_mvar_iff (Γ : Context 𝔸 X) (π π' : LPerm 𝔸) (x y : X) :
    (Γ ⊢ ntm.mvar (F := F) π x ≈α ntm.mvar π' y) = true ↔
      x = y ∧ ∀ n ∈ ds π π', (n, x) ∈ Γ := by
  simp [alphaEquiv]

/-- `alphaEquivList` relates two lists pointwise. -/
@[simp] lemma alphaEquivList_iff_forall₂ (Γ : Context 𝔸 X) (ss ts : List (ntm F X 𝔸)) :
    alphaEquivList Γ ss ts = true ↔ List.Forall₂ (fun s t => (Γ ⊢ s ≈α t) = true) ss ts := by
  induction ss generalizing ts with
  | nil => cases ts <;> simp [alphaEquivList]
  | cons s ss ih => cases ts <;> simp [alphaEquivList, ih]

/-- (eq-app) -/
@[simp] lemma alphaEquiv_fapp_iff (Γ : Context 𝔸 X) (f g : F) (ss ts : List (ntm F X 𝔸)) :
    (Γ ⊢ ntm.fapp f ss ≈α ntm.fapp g ts) = true ↔
      f = g ∧ List.Forall₂ (fun s t => (Γ ⊢ s ≈α t) = true) ss ts := by
  simp [alphaEquiv]

/-- (eq-abs1) -/
@[simp] lemma alphaEquiv_abs_self_iff (Γ : Context 𝔸 X) (a : 𝔸) (s t : ntm F X 𝔸) :
    (Γ ⊢ ntm.abs a s ≈α ntm.abs a t) = true ↔ (Γ ⊢ s ≈α t) = true := by
  simp [alphaEquiv]

/-- (eq-abs2) -/
@[simp] lemma alphaEquiv_abs_ne_iff (Γ : Context 𝔸 X) {a b : 𝔸} (hab : a ≠ b)
    (s t : ntm F X 𝔸) :
    (Γ ⊢ ntm.abs a s ≈α ntm.abs b t) = true ↔
      (Γ ⊢ s.permute [(b, a)] ≈α t) = true ∧ (Γ ⊢ b # s) = true := by
  simp [alphaEquiv, hab]

/-! ### Different head constructors are never α-equivalent -/

section Mismatch

variable (Γ : Context 𝔸 X) (a b : 𝔸) (π : LPerm 𝔸) (x : X) (f : F)
  (s t : ntm F X 𝔸) (ts : List (ntm F X 𝔸))

@[simp] lemma alphaEquiv_atm_mvar : (Γ ⊢ ntm.atm (F := F) a ≈α ntm.mvar π x) = false := by
  simp [alphaEquiv]
@[simp] lemma alphaEquiv_atm_fapp : (Γ ⊢ ntm.atm a ≈α ntm.fapp f ts) = false := by
  simp [alphaEquiv]
@[simp] lemma alphaEquiv_atm_abs : (Γ ⊢ ntm.atm a ≈α ntm.abs b t) = false := by
  simp [alphaEquiv]
@[simp] lemma alphaEquiv_mvar_atm : (Γ ⊢ ntm.mvar (F := F) π x ≈α ntm.atm a) = false := by
  simp [alphaEquiv]
@[simp] lemma alphaEquiv_mvar_fapp : (Γ ⊢ ntm.mvar π x ≈α ntm.fapp f ts) = false := by
  simp [alphaEquiv]
@[simp] lemma alphaEquiv_mvar_abs : (Γ ⊢ ntm.mvar π x ≈α ntm.abs a t) = false := by
  simp [alphaEquiv]
@[simp] lemma alphaEquiv_fapp_atm : (Γ ⊢ ntm.fapp f ts ≈α ntm.atm a) = false := by
  simp [alphaEquiv]
@[simp] lemma alphaEquiv_fapp_mvar : (Γ ⊢ ntm.fapp f ts ≈α ntm.mvar π x) = false := by
  simp [alphaEquiv]
@[simp] lemma alphaEquiv_fapp_abs : (Γ ⊢ ntm.fapp f ts ≈α ntm.abs a t) = false := by
  simp [alphaEquiv]
@[simp] lemma alphaEquiv_abs_atm : (Γ ⊢ ntm.abs a s ≈α ntm.atm b) = false := by
  simp [alphaEquiv]
@[simp] lemma alphaEquiv_abs_mvar : (Γ ⊢ ntm.abs a s ≈α ntm.mvar π x) = false := by
  simp [alphaEquiv]
@[simp] lemma alphaEquiv_abs_fapp : (Γ ⊢ ntm.abs a s ≈α ntm.fapp f ts) = false := by
  simp [alphaEquiv]

end Mismatch

end Nominal
