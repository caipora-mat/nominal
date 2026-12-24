import Nominal.Syntax.Terms
import Nominal.Syntax.LPerm

/-!
# Freshness

The freshness judgment `Γ ⊢ a # t`, computed by the `Bool`-valued `fresh`. A context `Γ` is a
finite set of pairs `(a, X)`, each assuming that `a` is fresh for the metavariable `X`.

## Main results

* `fresh_equivariance`: `Γ ⊢ a # t` iff `Γ ⊢ π · a # π · t`.
* `fresh_permute_ds_empty`: two permutations with `ds π π' = ∅` give the same freshness.
* `fresh_mono`: freshness is monotone in the context.
-/

namespace Nominal

open Core

variable {F X 𝔸 : Type*} [DecidableEq F] [DecidableEq X] [Name 𝔸]

/-- Freshness context: a finite set of pairs `(a, X)` meaning atom `a` is fresh for metavariable `X`. -/
abbrev Context (𝔸 X : Type*) [Name 𝔸] [DecidableEq X] := Finset (𝔸 × X)

mutual
  /-- Decidable freshness: `fresh Γ a t` checks whether atom `a` is fresh for term `t` under context `Γ`. -/
  def fresh
    (Γ : Context 𝔸 X) (a : 𝔸) : ntm F X 𝔸 → Bool
    | ntm.atm b       => a ≠ b                            -- (#ab)
    | ntm.mvar π x    => (LPerm.apply π.reverse a, x) ∈ Γ  -- (#X)
    | ntm.fapp _ ts   => freshList Γ a ts                 -- (#f)/(#tup)
    | ntm.abs b t     => a = b ∨ fresh Γ a t              -- (#absa)/(#absb)

  /-- Auxiliary for `fresh`: checks freshness across a list of terms. -/
  def freshList
    (Γ : Context 𝔸 X) (a : 𝔸) : List (ntm F X 𝔸) → Bool
    | []      => true
    | t :: ts => fresh Γ a t ∧ freshList Γ a ts
end

/-- Freshness judgment: `Γ ⊢ a # t` means atom `a` is fresh for term `t` under context `Γ`. -/
scoped notation:50 Γ:51 " ⊢ " a:51 " # " t:51 => fresh Γ a t

lemma fresh_atm (Γ : Context 𝔸 X) (a b : 𝔸) :
    (Γ ⊢ a # ntm.atm (F := F) b) = (a ≠ b) := by
  simp [fresh]

lemma fresh_mvar_id (Γ : Context 𝔸 X) (a : 𝔸) (x : X) :
    (Γ ⊢ a # ntm.mvar (F := F) [] x) = ((a, x) ∈ Γ) := by
  simp [fresh]

mutual
  /-- Freshness is equivariant: permuting both the atom and the term preserves freshness. -/
  theorem fresh_equivariance (Γ : Context 𝔸 X) (a : 𝔸)
  (t : ntm F X 𝔸) (π : LPerm 𝔸) :
  (Γ ⊢ a # t) = (Γ ⊢ LPerm.apply π a # t.permute π) := by
    match t with
    | ntm.atm b =>
      simp only [fresh, ntm.permute]
      have h := (LPerm.apply_injective π).eq_iff (a := a) (b := b)
      simp [h]

    | ntm.mvar σ x =>
      simp only [fresh, ntm.permute]
      simp only [List.reverse_append]
      simp only [LPerm.apply_append]
      simp only [LPerm.apply_reverse_left]
    | ntm.fapp f ts =>
      simp only [fresh, ntm.permute]
      exact freshList_equivariance Γ a ts π

    | ntm.abs b t =>
      simp only [fresh, ntm.permute]
      rw [fresh_equivariance Γ a t π]
      congr 1
      simp [(LPerm.apply_injective π).eq_iff]

  /-- Collects all atoms appearing in a list permutation. -/
  theorem freshList_equivariance (Γ : Context 𝔸 X) (a : 𝔸) (ts : List (ntm F X 𝔸)) (π : LPerm 𝔸) :
      freshList Γ a ts = freshList Γ (LPerm.apply π a) (ts.map (ntm.permute π)) := by
    match ts with
    | [] => simp [freshList]
    | t :: ts =>
      simp only [freshList, List.map_cons]
      rw [fresh_equivariance Γ a t π]
      rw [freshList_equivariance Γ a ts π]
end

mutual
/-- If `π` and `π'` agree on all atoms, permuting a term by either gives the same freshness
    judgement. -/
  theorem fresh_permute_ds_empty (Γ : Context 𝔸 X) (a : 𝔸) (s : ntm F X 𝔸) (π π' : LPerm 𝔸)
      (h : ds π π' = ∅) :
      (Γ ⊢ a # ntm.permute π s) = (Γ ⊢ a # ntm.permute π' s) := by
    match s with
    | ntm.atm b =>
      simp only [ntm.permute, fresh, ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_not,
        decide_eq_decide]
      rw [LPerm.apply_eq_of_ds_empty π π' h b]

    | ntm.mvar σ x =>
      simp only [ntm.permute, fresh, List.reverse_append, decide_eq_decide]
      rw [LPerm.apply_append, LPerm.apply_append, LPerm.apply_reverse_eq_of_ds_empty π π' h]

    | ntm.fapp f ts =>
      simp only [ntm.permute, fresh]
      exact freshList_permute_ds_empty Γ a ts π π' h

    | ntm.abs b t =>
      simp only [ntm.permute, fresh, Bool.decide_or, Bool.decide_eq_true]
      rw [LPerm.apply_eq_of_ds_empty π π' h, fresh_permute_ds_empty Γ a t π π' h]

  theorem freshList_permute_ds_empty (Γ : Context 𝔸 X) (a : 𝔸) (ts : List (ntm F X 𝔸))
      (π π' : LPerm 𝔸) (h : ds π π' = ∅) :
      freshList Γ a (ts.map (ntm.permute π)) = freshList Γ a (ts.map (ntm.permute π')) := by
    match ts with
    | [] => simp [freshList]
    | t :: ts' =>
      simp only [List.map_cons, freshList]
      rw [fresh_permute_ds_empty Γ a t π π' h,
          freshList_permute_ds_empty Γ a ts' π π' h]
end

mutual
  /-- Freshness is monotone in the context. -/
  theorem fresh_mono {Γ Γ' : Context 𝔸 X} (hsub : Γ ⊆ Γ') (a : 𝔸) (t : ntm F X 𝔸)
      (h : (Γ ⊢ a # t) = true) : (Γ' ⊢ a # t) = true := by
    match t with
    | ntm.atm _ => exact h
    | ntm.mvar π x =>
      simp only [fresh, decide_eq_true_eq] at h ⊢
      exact hsub h
    | ntm.fapp _ ts =>
      simp only [fresh] at h ⊢
      exact freshList_mono hsub a ts h
    | ntm.abs b s =>
      simp only [fresh, Bool.decide_or, Bool.decide_eq_true, Bool.or_eq_true,
                 decide_eq_true_eq] at h ⊢
      rcases h with hab | hs
      · exact Or.inl hab
      · exact Or.inr (fresh_mono hsub a s hs)

  theorem freshList_mono {Γ Γ' : Context 𝔸 X} (hsub : Γ ⊆ Γ') (a : 𝔸)
      (ts : List (ntm F X 𝔸)) (h : freshList Γ a ts = true) :
      freshList Γ' a ts = true := by
    match ts with
    | [] => rfl
    | t :: ts' =>
      simp only [freshList, Bool.decide_and, Bool.decide_eq_true, Bool.and_eq_true] at h ⊢
      obtain ⟨h1, h2⟩ := h
      exact ⟨fresh_mono hsub a t h1, freshList_mono hsub a ts' h2⟩
end

end Nominal
