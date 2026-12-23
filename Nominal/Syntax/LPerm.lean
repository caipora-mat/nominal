import Nominal.Core
import Mathlib.Data.Finset.Basic

namespace Nominal

open Core

abbrev Swap (A : Type*) := A × A
abbrev LPerm (A : Type*) := List (Swap A)

open Equiv

section

variable {𝔸 : Type*} [Name 𝔸]

def swapApply : Swap 𝔸 → 𝔸 → 𝔸
  | (a, b), c => if c = a then b
                   else if c = b then a
                     else c

def LPermApply : LPerm 𝔸 -> 𝔸 -> 𝔸
  | [], c => c
  | s :: sl, c => LPermApply sl (swapApply s c)


/- lemmas -/

/-- Swapping (a, b) is the same as swapping (b, a). -/
lemma swapApply_symm (a b : 𝔸) : swapApply (a, b) = swapApply (b, a) := by
  ext c
  by_cases h₁ : c = a
  · subst h₁
    simp [swapApply, eq_comm]
  · by_cases h₂ : c = b
    · subst h₂
      simp [swapApply, h₁]
    · simp [swapApply, h₁, h₂]

/-- Applying a singleton list permutation reduces to a single swap. -/
@[simp]
lemma LPermApply_singleton (s : Swap 𝔸) : LPermApply [s] = swapApply s := by
  ext a
  simp [LPermApply]

/-- Applying a swap twice yields the original value (swaps are involutions). -/
@[simp]
lemma swapApply_involutive (s : Swap 𝔸) (a : 𝔸) : swapApply s (swapApply s a) = a := by
  simp [swapApply]
  rcases s with ⟨x, y⟩
  by_cases h₁ : a = x
  · subst h₁
    simp
  · by_cases h₂ : a = y
    · subst h₂
      simp [h₁]
    · simp [h₁, h₂]

/-- Swapping a name with itself is the identity. -/
@[simp]
lemma swapApply_self (a c : 𝔸) : swapApply (a, a) c = c := by
   by_cases h : c = a <;> simp [swapApply, h]

/-- Applying swap (a, b) to a yields b. -/
@[simp]
lemma swapApply_left (a b : 𝔸) : swapApply (a, b) a = b := by
  simp [swapApply]

/-- Applying swap (a, b) to b yields a. -/
@[simp]
lemma swapApply_right (a b : 𝔸) : swapApply (a, b) b = a := by
  simp [swapApply]

/-- A swap leaves names other than a and b unchanged. -/
lemma swapApply_other (a b c : 𝔸) (ha : c ≠ a) (hb : c ≠ b) : swapApply (a, b) c = c := by
  simp only [swapApply]
  split
  · exfalso
    trivial
  · trivial

/-- Swap application is injective (follows from involutivity). -/
lemma swapApply_injective (s : Swap 𝔸) : Function.Injective (swapApply s) := by
  intro a1 a2 h
  have h' := congrArg (swapApply s) h
  simp [swapApply_involutive] at h'
  trivial
  
/-- Swap application is surjective (the swap itself provides preimages). -/
lemma swapApply_surjective (s : Swap 𝔸) : Function.Surjective (swapApply s) := by
  intro y
  use (swapApply s y)
  rw [swapApply_involutive]

/-- Applying the empty permutation is the identity. -/
@[simp]
lemma LPermApply_nil (c : 𝔸) : LPermApply [] c = c := by
  simp [LPermApply]

/-- Applying a cons permutation unfolds to applying the head swap then the tail. -/
@[simp]
lemma LPermApply_cons (s : Swap 𝔸) (p : LPerm 𝔸) (a : 𝔸) :
    LPermApply (s :: p) a = LPermApply p (swapApply s a) := by
  simp [LPermApply]

/-- Applying concatenated permutations is the composition of their applications. -/
lemma LPermApply_append (p q : LPerm 𝔸) (a : 𝔸) :
    LPermApply (p ++ q) a = LPermApply q (LPermApply p a) := by
  induction p generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append]
    rw [LPermApply_cons]
    rw [ih]
    rw [LPermApply_cons]

/-- Left inverse: reverse · p = id -/
lemma LPermApply_reverse_left (p : LPerm 𝔸) (a : 𝔸) :
    LPermApply (List.reverse p) (LPermApply p a) = a := by
  induction p generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [LPermApply_cons]
    simp [List.reverse_cons, LPermApply_append, ih]

/-- Right inverse: p · reverse = id -/
lemma LPermApply_reverse_right (p : LPerm 𝔸) (a : 𝔸) :
    LPermApply p (LPermApply (List.reverse p) a) = a := by
  have h := LPermApply_reverse_left (List.reverse p) a
  simp only [List.reverse_reverse] at h
  exact h

/-- List permutation application is injective (follows from reverse being its inverse). -/
lemma LPermApply_injective (p : LPerm 𝔸) : Function.Injective (LPermApply p) := by
  intro a1 a2 h
  have h' := congrArg (LPermApply p.reverse) h
  simp [LPermApply_reverse_left] at h'
  trivial

/-- List permutation application is surjective (the reverse provides preimages). -/
lemma LPermApply_surjective (p : LPerm 𝔸) : Function.Surjective (LPermApply p) := by
  intro y
  use (LPermApply p.reverse y)
  have := LPermApply_reverse_left (p := p.reverse) (a := y)
  simpa [List.reverse_reverse]

lemma LPermApply_eq_self_iff_eq_reverse_apply (a : 𝔸) (π : LPerm 𝔸) :
    LPermApply π a = a ↔ a = LPermApply (List.reverse π) a := by
  constructor
  · intro h
    have h := congrArg (LPermApply π.reverse) h
    simp [LPermApply_reverse_left] at h
    trivial
  · intro h
    have h := congrArg (LPermApply π) h
    simp [LPermApply_reverse_right] at h
    trivial

/-- Swap-conjugation: applying `π` after a swap `(b, a)` is the same as applying the swap of
    the permuted atoms `(π b, π a)` after `π`. -/
lemma LPermApply_swap_conjugate (π : LPerm 𝔸) (a b c : 𝔸) :
    LPermApply π (swapApply (b, a) c) =
      swapApply (LPermApply π b, LPermApply π a) (LPermApply π c) := by
  by_cases hcb : c = b
  · subst hcb
    rw [swapApply_left, swapApply_left]
  · by_cases hca : c = a
    · subst hca
      rw [swapApply_right, swapApply_right]
    · have hπcb : LPermApply π c ≠ LPermApply π b := by
        intro heq
        exact hcb (LPermApply_injective π heq)
      have hπca : LPermApply π c ≠ LPermApply π a := by
        intro heq
        exact hca (LPermApply_injective π heq)
      rw [swapApply_other _ _ _ hcb hca,
          swapApply_other _ _ _ hπcb hπca]

end

/-! ### Atoms of a permutation and the difference set `ds π π'` -/

variable {𝔸 : Type*} [Name 𝔸]

def LPerm.atoms [Name 𝔸] : LPerm 𝔸 → Finset 𝔸
   | []           => ∅
   | (a, b) :: π  => {a, b} ∪ LPerm.atoms π

/-- Difference set: {n | π·n ≠ π'·n} -/
def ds [Name 𝔸] (π π' : LPerm 𝔸) : Finset 𝔸 :=
  (LPerm.atoms π ∪ LPerm.atoms π').filter fun n =>
    LPermApply π n ≠ LPermApply π' n

lemma ds_comm (π π' : LPerm 𝔸) : ds π π' = ds π' π := by
    ext n
    simp only [ds, Finset.mem_filter, Finset.mem_union, ne_eq]
    tauto

@[simp]
lemma LPerm.atoms_append (π π' : LPerm 𝔸) :
    (π ++ π').atoms = π.atoms ∪ π'.atoms := by
  induction π with
  | nil => simp [LPerm.atoms]
  | cons s τ ih =>
    rcases s with ⟨a, b⟩
    simp only [List.cons_append, LPerm.atoms, Finset.insert_union, Finset.singleton_union]
    rw [<- ih]

@[simp]
lemma LPerm.atoms_reverse (π : LPerm 𝔸) :
    LPerm.atoms (π.reverse) = π.atoms := by
  induction π with
  | nil => simp
  | cons s τ ih =>
    rcases s with ⟨a, b⟩
    simp only [List.reverse_cons, LPerm.atoms_append]
    rw [ih]
    simp [LPerm.atoms]

/-- A permutation fixes any atom not in its atom set. -/
lemma LPermApply_not_mem_atoms (π : LPerm 𝔸) (a : 𝔸) (h : a ∉ LPerm.atoms π) :
    LPermApply π a = a := by
  induction π with
  | nil => simp [LPermApply]
  | cons s ps ih =>
    rcases s with ⟨x, y⟩
    simp only [LPerm.atoms, Finset.mem_union] at h
    push_neg at h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    rw [LPermApply_cons]
    rcases h with ⟨⟨hax, hay⟩, h⟩
    rw [swapApply_other]
    · exact ih h
    · exact hax
    · exact hay

lemma ds_perm_swap (σ σ' π : LPerm 𝔸) :
    ds (σ ++ π) σ' = ds σ (σ' ++ π.reverse) := by
  ext n
  simp only [ds, Finset.mem_filter, Finset.mem_union, ne_eq,
             LPerm.atoms_append, LPerm.atoms_reverse, LPermApply_append]
  constructor
  · rintro ⟨hmem, hne⟩
    refine ⟨?_, fun heq => hne ?_⟩
    · rcases hmem with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · rw [heq, LPermApply_reverse_right]
  · rintro ⟨hmem, hne⟩
    refine ⟨?_, fun heq => hne ?_⟩
    · rcases hmem with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    · rw [← heq, LPermApply_reverse_left]

lemma ds_trans (π₁ π₂ π₃ : LPerm 𝔸) :
    ∀ n, n ∈ ds π₁ π₃ → n ∈ ds π₁ π₂ ∨ n ∈ ds π₂ π₃ := by
  intro n hn
  simp only [ds, Finset.mem_filter, Finset.mem_union, ne_eq] at hn ⊢
  obtain ⟨hmem, hne⟩ := hn
  by_cases hc : LPermApply π₁ n = LPermApply π₂ n
  · right
    refine ⟨?_, fun heq => hne (hc.trans heq)⟩
    by_cases h2 : n ∈ π₂.atoms
    · exact Or.inl h2
    · right
      by_contra h3
      apply hne
      rw [hc, LPermApply_not_mem_atoms π₂ n h2, LPermApply_not_mem_atoms π₃ n h3]
  · left
    refine ⟨?_, hc⟩
    by_cases h1 : n ∈ π₁.atoms
    · exact Or.inl h1
    · right
      by_contra h2
      apply hc
      rw [LPermApply_not_mem_atoms π₁ n h1, LPermApply_not_mem_atoms π₂ n h2]

lemma ds_append (σ σ' π : LPerm 𝔸) :
    ds σ σ' = ds (σ ++ π) (σ' ++ π) := by
  ext n
  simp only [ds, Finset.mem_filter, Finset.mem_union, LPerm.atoms_append,
             LPermApply_append, ne_eq]
  constructor
  · rintro ⟨hmem, hne⟩
    refine ⟨?_, fun h => hne (LPermApply_injective π h)⟩
    rcases hmem with (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
  · rintro ⟨hmem, hne⟩
    replace hne : LPermApply σ n ≠ LPermApply σ' n := fun h => hne (by rw [h])
    rcases hmem with (h | h) | h
    · exact ⟨Or.inl h, hne⟩
    · refine ⟨?_, hne⟩
      by_contra hnot
      push_neg at hnot
      apply hne
      rw [LPermApply_not_mem_atoms σ n hnot.1, LPermApply_not_mem_atoms σ' n hnot.2]
    · rcases h with h | h
      · exact ⟨Or.inr h, hne⟩
      · refine ⟨?_, hne⟩
        by_contra hnot
        push_neg at hnot
        apply hne
        rw [LPermApply_not_mem_atoms σ n hnot.1,
            LPermApply_not_mem_atoms σ' n hnot.2]

/-- Swap-conjugation at the LPerm level: `[(b,a)] ++ π` and `π ++ [(π b, π a)]` apply
    identically to every atom, so their difference set is empty. -/
lemma ds_swap_conjugate (π : LPerm 𝔸) (a b : 𝔸) :
    ds ([(b, a)] ++ π) (π ++ [(LPermApply π b, LPermApply π a)]) = ∅ := by
  have hpw : ∀ n, LPermApply ([(b, a)] ++ π) n
      = LPermApply (π ++ [(LPermApply π b, LPermApply π a)]) n := by
    intro n
    rw [LPermApply_append, LPermApply_append]
    simp only [LPermApply_cons, LPermApply_nil]
    exact LPermApply_swap_conjugate π a b n
  ext n
  simp only [ds, Finset.mem_filter, Finset.mem_union, ne_eq, Finset.notMem_empty, iff_false,
             not_and, not_not]
  intro _
  exact hpw n

/-- Key consequence of `ds π π' = ∅`: the two permutations act identically on every atom. -/
lemma LPermApply_eq_of_ds_empty (π π' : LPerm 𝔸) (h : ds π π' = ∅) (a : 𝔸) :
    LPermApply π a = LPermApply π' a := by
  by_contra hne
  have : a ∈ ds π π' := by
    simp only [ds, Finset.mem_filter, Finset.mem_union, ne_eq]
    refine ⟨?_, hne⟩
    by_contra hnot
    push_neg at hnot
    apply hne
    rw [LPermApply_not_mem_atoms π a hnot.1, LPermApply_not_mem_atoms π' a hnot.2]
  rw [h] at this
  simp only [Finset.notMem_empty] at this

lemma LPermApply_reverse_eq_of_ds_empty (π π' : LPerm 𝔸) (h : ds π π' = ∅) (a : 𝔸) :
    LPermApply π.reverse a = LPermApply π'.reverse a := by
  have h1 := LPermApply_eq_of_ds_empty π π' h (LPermApply π.reverse a)
  rw [LPermApply_reverse_right] at h1
  have h2 := congrArg (LPermApply π'.reverse) h1
  rw [LPermApply_reverse_left] at h2
  exact h2.symm

lemma ds_append_eq_of_ds_empty (σ τ π π' : LPerm 𝔸) (h : ds π π' = ∅) :
    ds (σ ++ π) τ = ds (σ ++ π') τ := by
  ext n
  simp only [ds, Finset.mem_filter, Finset.mem_union, ne_eq,
             LPerm.atoms_append, LPermApply_append]
  have hpw : LPermApply π (LPermApply σ n) = LPermApply π' (LPermApply σ n) :=
    LPermApply_eq_of_ds_empty π π' h _
  rw [hpw]
  refine and_congr_left fun hne => ?_
  constructor
  · rintro ((hσ | hπ) | hτ)
    · exact Or.inl (Or.inl hσ)
    · by_cases hπ' : n ∈ π'.atoms
      · exact Or.inl (Or.inr hπ')
      · by_cases hσ' : n ∈ σ.atoms
        · exact Or.inl (Or.inl hσ')
        · by_cases hτ' : n ∈ τ.atoms
          · exact Or.inr hτ'
          · exfalso; apply hne
            rw [LPermApply_not_mem_atoms σ n hσ',
                LPermApply_not_mem_atoms π' n hπ',
                LPermApply_not_mem_atoms τ n hτ']
    · exact Or.inr hτ
  · rintro ((hσ | hπ') | hτ)
    · exact Or.inl (Or.inl hσ)
    · by_cases hπ : n ∈ π.atoms
      · exact Or.inl (Or.inr hπ)
      · by_cases hσ' : n ∈ σ.atoms
        · exact Or.inl (Or.inl hσ')
        · by_cases hτ' : n ∈ τ.atoms
          · exact Or.inr hτ'
          · exfalso; apply hne
            rw [LPermApply_not_mem_atoms σ n hσ',
                LPermApply_not_mem_atoms π n hπ,
                LPermApply_not_mem_atoms τ n hτ'] at *
            exact hpw.symm
    · exact Or.inr hτ

lemma ds_reverse_nil (π : LPerm 𝔸) : ds (π ++ π.reverse) [] = ∅ := by
  simp [ds]
  intro n hn
  simp [LPermApply_append, LPermApply_reverse_left]

lemma ds_swap_symm (a b : 𝔸) : ds [(a,b)] [(b,a)] = ∅ := by
  simp [ds]
  intro n hn
  simp [swapApply_symm]

lemma LPermApply_eq_iff_not_mem_ds (a : 𝔸) (π π' : LPerm 𝔸) :
    LPermApply π a = LPermApply π' a ↔ a ∉ ds π π' := by
  constructor
  · intro h
    simp [ds]
    intro hmem
    exact h
  · intro h
    simp [ds] at h
    by_cases ha : a ∈ π.atoms ∨ a ∈ π'.atoms
    · exact h ha                                                                                                                                    
    · push_neg at ha
      rw [LPermApply_not_mem_atoms _ _ ha.1, LPermApply_not_mem_atoms _ _ ha.2]

lemma ds_append_swap_sub (π π' : LPerm 𝔸) (b : 𝔸) (a : 𝔸) (hab : a ≠ b) :
    a ∈ ds (π ++ [(LPermApply π' b, LPermApply π b)]) π' → a ∈ ds π π' := by
  simp only [ds, LPerm.atoms_append, Finset.union_assoc, Finset.mem_filter, Finset.mem_union, and_imp]
  intro h h'
  constructor
  · have hmem : a ∈ (π ++ [(LPermApply π' b, LPermApply π b)]).atoms ∨ a ∈ π'.atoms := by
      by_contra hnot
      push_neg at hnot
      exact h' (by rw [LPermApply_not_mem_atoms _ _ hnot.1, LPermApply_not_mem_atoms _ _ hnot.2])
    by_contra hnot
    push_neg at hnot
    apply h'
    rw [LPermApply_append, LPermApply_not_mem_atoms _ _ hnot.1, LPermApply_not_mem_atoms _ _ hnot.2]
    simp only [LPermApply_cons, LPermApply_nil]
    rw [swapApply_other]
    · intro heq; exact hab (by
        rw [← LPermApply_reverse_left π' b, ← heq,
            LPermApply_not_mem_atoms _ _ (LPerm.atoms_reverse π' ▸ hnot.2)])
    · intro heq; exact hab (by
        rw [← LPermApply_reverse_left π b, ← heq,
            LPermApply_not_mem_atoms _ _ (LPerm.atoms_reverse π ▸ hnot.1)]) 
  · intro heq
    apply h'
    rw [LPermApply_append, heq]
    simp only [LPermApply_cons, LPermApply_nil]
    rw [swapApply_other]
    · intro h; exact hab (LPermApply_injective π' h) 
    · intro h; exact hab (LPermApply_injective π (h.symm ▸ heq))

/-- Computable list of atoms in a permutation. -/
def LPerm.atomsList : LPerm 𝔸 → List 𝔸
  | []           => []
  | (a, b) :: ps => a :: b :: LPerm.atomsList ps

/-- Computable difference list (may contain duplicates). -/
def dsList (π π' : LPerm 𝔸) : List 𝔸 :=
  (LPerm.atomsList π ++ LPerm.atomsList π').filter fun n =>
    LPermApply π n ≠ LPermApply π' n

lemma LPerm.mem_atomsList_iff (n : 𝔸) (π : LPerm 𝔸) :
    n ∈ LPerm.atomsList π ↔ n ∈ LPerm.atoms π := by
  induction π with
  | nil => simp [LPerm.atomsList, LPerm.atoms]
  | cons p π ih =>
    obtain ⟨a, b⟩ := p
    simp [LPerm.atomsList, LPerm.atoms, ih]

lemma mem_dsList_iff_mem_ds (n : 𝔸) (π π' : LPerm 𝔸) :
    n ∈ dsList π π' ↔ n ∈ ds π π' := by
  simp only [dsList, ds, List.mem_filter, Finset.mem_filter, Finset.mem_union,
             List.mem_append, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
  rw [LPerm.mem_atomsList_iff, LPerm.mem_atomsList_iff]

/-! ### Where a permutation sends an atom -/

lemma swapApply_mem (b c a : 𝔸) : swapApply (b, c) a ∈ ({a, b, c} : Finset 𝔸) := by
  simp only [swapApply]
  split_ifs <;> simp

/-- A permutation sends an atom to itself or to one of its own atoms. -/
lemma LPermApply_mem_insert_atoms (π : LPerm 𝔸) (a : 𝔸) :
    LPermApply π a ∈ insert a (LPerm.atoms π) := by
  induction π generalizing a with
  | nil => simp [LPermApply_nil]
  | cons s π ih =>
    obtain ⟨b, c⟩ := s
    rw [LPermApply_cons]
    have h1 := ih (swapApply (b, c) a)
    have h2 := swapApply_mem b c a
    simp only [LPerm.atoms, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at h1 h2 ⊢
    rcases h1 with h1 | h1
    · rw [h1]; tauto
    · exact Or.inr (Or.inr h1)

end Nominal
