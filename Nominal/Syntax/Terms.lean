import Nominal.Core
import Nominal.Syntax.LPerm
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Multiset.Basic

/-!
# Nominal terms

Nominal terms `ntm F X 𝔸` over function symbols `F`, metavariables `X` and atoms `𝔸`: atoms,
suspensions `π · X`, applications `f(t₁, …, tₙ)` and abstractions `[a]t`. This file defines the
permutation action `ntm.permute`, the size `ntmSize` used as a termination measure, and the set
`ntm.atoms` of atoms of a term.
-/

namespace Nominal

open Core

/-- Nominal terms over function symbols `F`, metavariables `X`, and atoms `𝔸`. -/
inductive ntm (F X 𝔸 : Type*) [DecidableEq F] [DecidableEq X] [Name 𝔸] where
  | atm : 𝔸 → ntm F X 𝔸
  | mvar : LPerm 𝔸 → X → ntm F X 𝔸
  | fapp : F → List (ntm F X 𝔸) → ntm F X 𝔸
  | abs : 𝔸 → ntm F X 𝔸 → ntm F X 𝔸

variable {F X 𝔸 : Type*} [DecidableEq F] [DecidableEq X] [Name 𝔸]

/-- Permutation action on nominal terms: applies `π` to all atoms in the term. -/
def ntm.permute (π : LPerm 𝔸) : ntm F X 𝔸 → ntm F X 𝔸
    | ntm.atm a       => ntm.atm (LPerm.apply π a)
    | ntm.mvar σ x    => ntm.mvar (σ ++ π) x
    | ntm.fapp f ts   => ntm.fapp f (ts.map (ntm.permute π))
    | ntm.abs a t     => ntm.abs (LPerm.apply π a) (ntm.permute π t)

/-- Size of a nominal term, used as a termination measure. -/
def ntmSize : ntm F X 𝔸 → ℕ
  | ntm.atm _      => 1
  | ntm.mvar _ _   => 1
  | ntm.fapp _ ts  => 1 + ntmSizeList ts
  | ntm.abs _ t    => 1 + ntmSize t
where
  ntmSizeList : List (ntm F X 𝔸) → ℕ
    | []      => 0
    | t :: ts => 1 + ntmSize t + ntmSizeList ts

mutual
  lemma ntmSize_permute (t : ntm F X 𝔸) (π : LPerm 𝔸) :
      ntmSize (ntm.permute π t) = ntmSize t := by
    match t with
    | .atm a => simp [ntmSize, ntm.permute]
    | .mvar σ x => simp [ntmSize, ntm.permute]
    | .fapp f ts =>
      simp only [ntm.permute, ntmSize]
      congr 1
      exact ntmSizeList_permute ts π
  
    | .abs a t => 
      simp only [ntm.permute, ntmSize, Nat.add_left_cancel_iff]
      exact ntmSize_permute t π
  
  lemma ntmSizeList_permute (ts : List (ntm F X 𝔸)) (π : LPerm 𝔸) :
      ntmSize.ntmSizeList (List.map (ntm.permute π) ts) = ntmSize.ntmSizeList ts := by
    match ts with
    | [] => simp
    | t :: ts => 
      simp only [List.map_cons, ntmSize.ntmSizeList]
      congr 1
      · congr 1
        exact ntmSize_permute t π
      · exact ntmSizeList_permute ts π 
end

lemma ntmSize_pos (t : ntm F X 𝔸) : 0 < ntmSize t := by
  match t with
  | .atm _ =>
      simp [ntmSize]
  | .mvar _ _ =>
      simp [ntmSize]
  | .fapp f ts =>
      simp [ntmSize]
  | .abs x t =>
      simp [ntmSize]

/-- Elements of a list have size strictly less than the whole `fapp` term. -/
lemma ntmSize_lt_of_mem (t : ntm F X 𝔸) (ts : List (ntm F X 𝔸)) (h : t ∈ ts) :
    ntmSize t < 1 + ntmSize.ntmSizeList ts := by
  induction ts with
  | nil => exact absurd h (List.not_mem_nil)
  | cons hd tl ih =>
    simp only [ntmSize.ntmSizeList]
    rcases List.mem_cons.mp h with heq | hmem
    · subst heq; omega
    · have := ih hmem; omega

/-- The empty permutation acts as the identity on terms. -/
lemma ntm.permute_nil (t : ntm F X 𝔸) : ntm.permute [] t = t := by
  match t with
  | ntm.atm a => simp [ntm.permute]
  | .mvar π x => simp [ntm.permute]
  | .fapp f ts =>
    simp only [ntm.permute]
    congr 1
    conv_rhs => rw [show ts = ts.map id from (List.map_id ts).symm]
    apply List.map_congr_left
    intro t ht
    exact ntm.permute_nil t
  | .abs a t =>
    simp only [permute, LPerm.apply_nil, abs.injEq, true_and]
    exact ntm.permute_nil t
termination_by ntmSize t
decreasing_by
  · exact ntmSize_lt_of_mem _ _ ‹_›
  · simp [ntmSize]

/-- Permutation composition: permuting by `π` then `π'` equals permuting by `π ++ π'`. -/
lemma ntm.permute_append (u : ntm F X 𝔸) (π₁ π₂ : LPerm 𝔸) :
    ntm.permute π₂ (ntm.permute π₁ u) = ntm.permute (π₁ ++ π₂) u := by
  match u with
  | .atm a => simp [ntm.permute, LPerm.apply_append]
  | .mvar σ x => simp [ntm.permute, List.append_assoc]
  | .fapp f ts =>
    simp only [ntm.permute, List.map_map]
    congr 1
    apply List.map_congr_left
    intro t ht
    exact ntm.permute_append t π₁ π₂
  | .abs a t =>
    simp only [ntm.permute, LPerm.apply_append]
    rw [ntm.permute_append t π₁ π₂]

/-! ### Atoms of a term -/

mutual
  /-- Atoms occurring in a term, including those of suspended swaps. -/
  def ntm.atoms : ntm F X 𝔸 → Finset 𝔸
    | .atm a     => {a}
    | .mvar π _  => LPerm.atoms π
    | .fapp _ ts => ntmList.atoms ts
    | .abs a t   => insert a t.atoms

  def ntmList.atoms : List (ntm F X 𝔸) → Finset 𝔸
    | []      => ∅
    | t :: ts => t.atoms ∪ ntmList.atoms ts
end

mutual
  lemma ntm.atoms_permute_subset (π : LPerm 𝔸) :
      ∀ t : ntm F X 𝔸, (t.permute π).atoms ⊆ t.atoms ∪ LPerm.atoms π
    | .atm a => by
        intro z hz
        simp only [ntm.permute, ntm.atoms, Finset.mem_singleton] at hz
        subst hz
        have := LPerm.apply_mem_insert_atoms π a
        simpa [ntm.atoms] using this
    | .mvar σ x => by simp [ntm.permute, ntm.atoms, LPerm.atoms_append]
    | .fapp f ts => by
        simp only [ntm.permute, ntm.atoms]
        exact ntmList.atoms_permute_subset π ts
    | .abs a t => by
        intro z hz
        simp only [ntm.permute, ntm.atoms, Finset.mem_insert] at hz
        rcases hz with rfl | hz
        · have := LPerm.apply_mem_insert_atoms π a
          simp only [Finset.mem_insert] at this
          simp only [ntm.atoms, Finset.mem_union, Finset.mem_insert]
          tauto
        · have := ntm.atoms_permute_subset π t hz
          simp only [ntm.atoms, Finset.mem_union, Finset.mem_insert] at this ⊢
          tauto

  lemma ntmList.atoms_permute_subset (π : LPerm 𝔸) :
      ∀ ts : List (ntm F X 𝔸),
        ntmList.atoms (ts.map (ntm.permute π)) ⊆ ntmList.atoms ts ∪ LPerm.atoms π
    | [] => by simp [ntmList.atoms]
    | t :: ts => by
        intro z hz
        simp only [List.map_cons, ntmList.atoms, Finset.mem_union] at hz
        rcases hz with hz | hz
        · have := ntm.atoms_permute_subset π t hz
          simp only [ntmList.atoms, Finset.mem_union] at this ⊢
          tauto
        · have := ntmList.atoms_permute_subset π ts hz
          simp only [ntmList.atoms, Finset.mem_union] at this ⊢
          tauto
end

lemma ntmList.atoms_subset_of_mem {t : ntm F X 𝔸} {ts : List (ntm F X 𝔸)} (h : t ∈ ts) :
    t.atoms ⊆ ntmList.atoms ts := by
  induction ts with
  | nil => cases h
  | cons t' ts' ih =>
    simp only [ntmList.atoms]
    rcases List.mem_cons.mp h with rfl | h
    · exact Finset.subset_union_left
    · exact (ih h).trans Finset.subset_union_right

end Nominal
