import Nominal.Syntax.AlphaEquiv.Equivalence

/-!
# Terms up to α-equivalence

On paper a permutation is a bijection of atoms, so `π · (π⁻¹ · t) = t` holds by the group laws.
In the syntax a suspension stores its permutation as a list, and `ntm.permute` appends to that
list, so the two sides are different terms that are only α-equivalent. This file recovers the
paper reading by passing to the quotient: terms up to α-equivalence under `Γ` form a type
`AlphaTerm F Γ`, on which the finite permutations `FinitePerm 𝔸` act through `ntm.permute`.

Equalities such as `π • π⁻¹ • ⟦t⟧ = ⟦t⟧` are then instances of Mathlib's group-action lemmas
(`smul_inv_smul`, `inv_smul_smul`), and a chain of α-equivalences becomes a chain of `rw`s.

## Main definitions

* `alphaSetoid`, `AlphaTerm`: terms up to α-equivalence under a fixed context `Γ`.
* `AlphaTerm.instMulAction`: the action of `FinitePerm 𝔸` on `AlphaTerm F Γ`, the object-level
  action `ntm.permute` of the syntax. It differs from the meta-level action on raw terms
  (`ntm.instPermType`), which also renames the atoms inside suspensions.

## Main results

* `AlphaTerm.mk_eq_mk`: two classes are equal iff the terms are α-equivalent.
* `AlphaTerm.mk_permute`: `ntm.permute π` becomes the action of `π.toFinitePerm` on classes.
* `ntm.alphaEquiv_permute_reverse_permute_self`, `ntm.alphaEquiv_permute_permute_reverse_self`:
  `π · (π⁻¹ · t) ≈α t` and `π⁻¹ · (π · t) ≈α t`, as instances of the group-action laws.

## Implementation notes

`ρ • ⟦t⟧` permutes `t` by a list of swaps chosen to denote `ρ` (`LPerm.toFinitePerm_surjective`),
so the action is `noncomputable`. It is only used in proofs.
-/

namespace Nominal

open Core

variable {F X 𝔸 : Type*} [DecidableEq F] [DecidableEq X] [Name 𝔸]

/-! ### Terms up to α-equivalence -/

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

/-- Terms up to α-equivalence under the context `Γ`. -/
def AlphaTerm (F : Type*) [DecidableEq F] (Γ : Context 𝔸 X) := Quotient (alphaSetoid (F := F) Γ)

namespace AlphaTerm

variable {Γ : Context 𝔸 X}

/-- The α-equivalence class of a term under `Γ`. -/
def mk (Γ : Context 𝔸 X) (t : ntm F X 𝔸) : AlphaTerm F Γ := Quotient.mk _ t

lemma mk_eq_mk {s t : ntm F X 𝔸} : mk Γ s = mk Γ t ↔ (Γ ⊢ s ≈α t) = true :=
  Quotient.eq

@[elab_as_elim]
lemma ind {motive : AlphaTerm F Γ → Prop} (h : ∀ t, motive (mk Γ t)) (x : AlphaTerm F Γ) :
    motive x :=
  Quotient.ind h x

/-- Two lists of swaps denoting the same finite permutation give α-equivalent terms. -/
lemma permute_eq_of_toFinitePerm_eq {π π' : LPerm 𝔸}
    (h : π.toFinitePerm = π'.toFinitePerm) (t : ntm F X 𝔸) :
    mk Γ (t.permute π) = mk Γ (t.permute π') := by
  rw [mk_eq_mk]
  apply alphaEquiv_invariance_mp
  intro a ha
  simp only [ds, Finset.mem_filter, LPerm.toFinitePerm_eq_iff.mp h, ne_eq,
    not_true_eq_false, and_false] at ha

/-- `ρ` acts on a class by permuting a representative with a list of swaps denoting `ρ`. -/
noncomputable instance : SMul (FinitePerm 𝔸) (AlphaTerm F Γ) where
  smul ρ := Quotient.map (fun t => t.permute (LPerm.toFinitePerm_surjective ρ).choose)
    fun s t h => alphaEquiv_permute_congr Γ s t _ h

lemma mk_permute (π : LPerm 𝔸) (t : ntm F X 𝔸) :
    mk Γ (t.permute π) = π.toFinitePerm • mk Γ t :=
  (permute_eq_of_toFinitePerm_eq (LPerm.toFinitePerm_surjective _).choose_spec t).symm

noncomputable instance instMulAction : MulAction (FinitePerm 𝔸) (AlphaTerm F Γ) where
  one_smul x := by
    induction x using ind with | h t => ?_
    rw [← LPerm.toFinitePerm_nil, ← mk_permute, ntm.permute_nil]
  mul_smul ρ σ x := by
    obtain ⟨π, rfl⟩ := LPerm.toFinitePerm_surjective ρ
    obtain ⟨π', rfl⟩ := LPerm.toFinitePerm_surjective σ
    induction x using ind
    rw [← LPerm.toFinitePerm_append, ← mk_permute, ← mk_permute, ← mk_permute,
      ntm.permute_append]

end AlphaTerm

/-! ### A permutation followed by its inverse -/

/-- `π · (π⁻¹ · t) ≈α t`: the group law `π • π⁻¹ • x = x` on α-classes. -/
lemma ntm.alphaEquiv_permute_reverse_permute_self (Γ : Context 𝔸 X)
    (t : ntm F X 𝔸) (π : LPerm 𝔸) :
    (Γ ⊢ (t.permute π.reverse).permute π ≈α t) = true := by
  rw [← AlphaTerm.mk_eq_mk, AlphaTerm.mk_permute, AlphaTerm.mk_permute,
    LPerm.toFinitePerm_reverse, smul_inv_smul]

/-- `π⁻¹ · (π · t) ≈α t`: the group law `π⁻¹ • π • x = x` on α-classes. -/
lemma ntm.alphaEquiv_permute_permute_reverse_self (Γ : Context 𝔸 X)
    (t : ntm F X 𝔸) (π : LPerm 𝔸) :
    (Γ ⊢ (t.permute π).permute π.reverse ≈α t) = true := by
  rw [← AlphaTerm.mk_eq_mk, AlphaTerm.mk_permute, AlphaTerm.mk_permute,
    LPerm.toFinitePerm_reverse, inv_smul_smul]

end Nominal
