import Nominal.Syntax.AlphaEquiv
import Nominal.Syntax.Derivation
import Nominal.Syntax.Unification.Properties

/-!
# Proof API for the freshness and α-equivalence judgments

Freshness `Γ ⊢ a # t` and α-equivalence `Γ ⊢ s ≈α t` are `Bool`-valued functions (`fresh`,
`alphaEquiv`); a hypothesis or goal about them reads `(Γ ⊢ a # t) = true`. This file collects
the lemmas needed to work with them without unfolding their definitions.

## Main results

* `ntm.permute_atm`, `ntm.permute_mvar`, `ntm.permute_fapp`, `ntm.permute_abs` (and
  `swapApply_other` as a `simp` lemma): `simp` computes the permutation action on terms.
* Rule lemmas, one per inference rule, in `iff` form and tagged `@[simp]`:
  `fresh_atm_iff`, `fresh_mvar_iff`, `fresh_fapp_iff`, `fresh_abs_iff`,
  `alphaEquiv_atm_iff`, `alphaEquiv_mvar_iff`, `alphaEquiv_fapp_iff`,
  `alphaEquiv_abs_self_iff`, `alphaEquiv_abs_ne_iff`, and `= false` lemmas for terms with
  different head constructors.
* `alphaEquiv_equivalence`, `alphaSetoid`: α-equivalence under `Γ` is an equivalence relation.
* `fresh_induction`, `alphaEquiv_induction`: rule induction on a `Bool` hypothesis, one case
  per inference rule, through the inductive presentation in `Nominal.Syntax.Derivation`.
* `alphaEquiv_mono`: α-equivalence is monotone in the context, like `fresh_mono`.

## Implementation notes

This file is imported only by the root `Nominal.Syntax`, never by the files that prove the
properties of the judgments, so its `@[simp]` lemmas do not change the behaviour of `simp`
in those proofs.
-/

namespace Nominal

open Core

variable {F X 𝔸 : Type*} [DecidableEq F] [DecidableEq X] [Name 𝔸]

/-! ### Computing the permutation action

`alphaEquiv_abs_ne_iff` leaves a term `s.permute [(b, a)]`; these lemmas let `simp` push the
permutation down to the atoms and evaluate each swap. -/

@[simp] lemma ntm.permute_atm (π : LPerm 𝔸) (a : 𝔸) :
    (ntm.atm a : ntm F X 𝔸).permute π = .atm (LPermApply π a) := by
  simp [ntm.permute]

@[simp] lemma ntm.permute_mvar (π σ : LPerm 𝔸) (x : X) :
    (ntm.mvar σ x : ntm F X 𝔸).permute π = .mvar (σ ++ π) x := by
  simp [ntm.permute]

@[simp] lemma ntm.permute_fapp (π : LPerm 𝔸) (f : F) (ts : List (ntm F X 𝔸)) :
    (ntm.fapp f ts).permute π = .fapp f (ts.map (ntm.permute π)) := by
  simp [ntm.permute]

@[simp] lemma ntm.permute_abs (π : LPerm 𝔸) (a : 𝔸) (t : ntm F X 𝔸) :
    (ntm.abs a t).permute π = .abs (LPermApply π a) (t.permute π) := by
  simp [ntm.permute]

attribute [simp] swapApply_other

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

/-! ### α-equivalence is an equivalence relation -/

/-- `Γ ⊢ · ≈α ·` is an equivalence relation, for every context `Γ`. -/
theorem alphaEquiv_equivalence (Γ : Context 𝔸 X) :
    Equivalence (fun s t : ntm F X 𝔸 => (Γ ⊢ s ≈α t) = true) :=
  ⟨alphaEquiv_refl Γ, fun h => alphaEquiv_symm Γ _ _ h,
    fun h₁ h₂ => alphaEquiv_trans Γ _ _ _ h₁ h₂⟩

/-- The setoid of terms up to α-equivalence under `Γ`. -/
def alphaSetoid (Γ : Context 𝔸 X) : Setoid (ntm F X 𝔸) :=
  ⟨_, alphaEquiv_equivalence Γ⟩

@[simp] lemma alphaSetoid_r (Γ : Context 𝔸 X) (s t : ntm F X 𝔸) :
    (alphaSetoid Γ).r s t ↔ (Γ ⊢ s ≈α t) = true := Iff.rfl

/-! ### Rule induction

Induction over the derivation of a judgment, one case per inference rule. Use as
`induction t, h using fresh_induction` for `h : (Γ ⊢ a # t) = true` and
`induction s, t, h using alphaEquiv_induction` for `h : (Γ ⊢ s ≈α t) = true`. -/

/-- Rule induction for freshness: cases `atom`, `var`, `abs1`, `abs2` and `app`. -/
@[elab_as_elim]
theorem fresh_induction {Γ : Context 𝔸 X} {a : 𝔸}
    {motive : (t : ntm F X 𝔸) → (Γ ⊢ a # t) = true → Prop}
    (atom : ∀ {b : 𝔸} (hb : a ≠ b), motive (.atm b) ((fresh_atm_iff Γ a b).mpr hb))
    (var : ∀ {π : LPerm 𝔸} {x : X} (hx : (LPermApply π.reverse a, x) ∈ Γ),
      motive (.mvar π x) ((fresh_mvar_iff Γ a π x).mpr hx))
    (abs1 : ∀ {t : ntm F X 𝔸}, motive (.abs a t) ((fresh_abs_iff Γ a a t).mpr (.inl rfl)))
    (abs2 : ∀ {b : 𝔸} {t : ntm F X 𝔸}, a ≠ b → ∀ (ht : (Γ ⊢ a # t) = true), motive t ht →
      motive (.abs b t) ((fresh_abs_iff Γ a b t).mpr (.inr ht)))
    (app : ∀ {f : F} {ts : List (ntm F X 𝔸)} (hts : ∀ t ∈ ts, (Γ ⊢ a # t) = true),
      (∀ t (ht : t ∈ ts), motive t (hts t ht)) →
      motive (.fapp f ts) ((fresh_fapp_iff Γ a f ts).mpr hts))
    (t : ntm F X 𝔸) (h : (Γ ⊢ a # t) = true) : motive t h := by
  have key : ∀ t (hF : Fresh Γ a t), motive t ((fresh_iff_Fresh Γ a t).mpr hF) := by
    intro t hF
    induction hF with
    | atom hb => exact atom hb
    | var hx => exact var hx
    | abs1 => exact abs1
    | abs2 hb _ ih => exact abs2 hb _ ih
    | app _ ih => exact app _ ih
  exact key t ((fresh_iff_Fresh Γ a t).mp h)

/-- Rule induction for α-equivalence: cases `atom`, `var`, `abs1`, `abs2` and `app`. -/
@[elab_as_elim]
theorem alphaEquiv_induction {Γ : Context 𝔸 X}
    {motive : (s t : ntm F X 𝔸) → (Γ ⊢ s ≈α t) = true → Prop}
    (atom : ∀ (a : 𝔸), motive (.atm a) (.atm a) ((alphaEquiv_atm_iff Γ a a).mpr rfl))
    (var : ∀ {π π' : LPerm 𝔸} {x : X} (hx : ∀ n ∈ ds π π', (n, x) ∈ Γ),
      motive (.mvar π x) (.mvar π' x) ((alphaEquiv_mvar_iff Γ π π' x x).mpr ⟨rfl, hx⟩))
    (abs1 : ∀ {a : 𝔸} {s t : ntm F X 𝔸} (hst : (Γ ⊢ s ≈α t) = true), motive s t hst →
      motive (.abs a s) (.abs a t) ((alphaEquiv_abs_self_iff Γ a s t).mpr hst))
    (abs2 : ∀ {a b : 𝔸} {s t : ntm F X 𝔸} (hab : a ≠ b)
      (hst : (Γ ⊢ s.permute [(b, a)] ≈α t) = true) (hb : (Γ ⊢ b # s) = true),
      motive (s.permute [(b, a)]) t hst →
      motive (.abs a s) (.abs b t) ((alphaEquiv_abs_ne_iff Γ hab s t).mpr ⟨hst, hb⟩))
    (app : ∀ {f : F} {ss ts : List (ntm F X 𝔸)}
      (hss : List.Forall₂ (fun s t => (Γ ⊢ s ≈α t) = true) ss ts),
      List.Forall₂ (fun s t => ∃ h : (Γ ⊢ s ≈α t) = true, motive s t h) ss ts →
      motive (.fapp f ss) (.fapp f ts) ((alphaEquiv_fapp_iff Γ f f ss ts).mpr ⟨rfl, hss⟩))
    (s t : ntm F X 𝔸) (h : (Γ ⊢ s ≈α t) = true) : motive s t h := by
  refine AlphaEq.rec
    (motive_1 := fun s t hA => motive s t ((alphaEquiv_iff_AlphaEq Γ s t).mpr hA))
    (motive_2 := fun ss ts _ =>
      List.Forall₂ (fun s t => ∃ h : (Γ ⊢ s ≈α t) = true, motive s t h) ss ts)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ((alphaEquiv_iff_AlphaEq Γ s t).mp h)
  · exact atom
  · exact fun hx => var hx
  · exact fun _ ih => abs1 _ ih
  · exact fun hab _ hb ih => abs2 hab _ ((fresh_iff_Fresh Γ _ _).mpr hb) ih
  · intro f ss ts hL ih
    exact app ((alphaEquivList_iff_forall₂ Γ ss ts).mp
      ((alphaEquivList_iff_AlphaEqList Γ ss ts).mpr hL)) ih
  · exact List.Forall₂.nil
  · exact fun _ _ ih ihs => List.Forall₂.cons ⟨_, ih⟩ ihs

/-! ### Weakening -/

/-- α-equivalence is monotone in the context. -/
theorem alphaEquiv_mono {Γ Γ' : Context 𝔸 X} (hsub : Γ ⊆ Γ') (s t : ntm F X 𝔸)
    (h : (Γ ⊢ s ≈α t) = true) : (Γ' ⊢ s ≈α t) = true := by
  induction s, t, h using alphaEquiv_induction with
  | atom a => simp
  | var hx => simpa using fun n hn => hsub (hx n hn)
  | abs1 _ ih => simpa using ih
  | abs2 hab _ hb ih => simpa [hab] using ⟨ih, fresh_mono hsub _ _ hb⟩
  | app _ ih => simpa using ih.imp fun _ _ ⟨_, h⟩ => h

end Nominal
