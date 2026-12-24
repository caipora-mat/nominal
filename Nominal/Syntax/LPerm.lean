import Nominal.Core
import Mathlib.Data.Finset.Basic

/-!
# Swaps and list permutations of atoms

A permutation of atoms is a list of swaps, `LPerm 𝔸 := List (Swap 𝔸)`, applied head first by
`LPerm.apply`. Different lists can act the same way on atoms; the difference set `ds π π'`
collects the atoms on which two lists disagree.

## Main definitions

* `Swap.apply`, `LPerm.apply`: the action of a swap and of a list of swaps on atoms.
* `LPerm.atoms`: the atoms mentioned in a list of swaps.
* `ds π π'`: the atoms `n` with `π · n ≠ π' · n`. `dsList` is a computable version.

## Main results

* `LPerm.apply_append`, `LPerm.apply_reverse_left`, `LPerm.apply_reverse_right`: application
  respects concatenation, and `π.reverse` is the inverse of `π`.
* `LPerm.apply_eq_iff_not_mem_ds`: `π` and `π'` agree on `a` iff `a ∉ ds π π'`.
* `LPerm.toFinitePerm`, `LPerm.toFinitePerm_surjective`: a list of swaps denotes a finite
  permutation, concatenation is composition, reverse is inverse, and every finite permutation
  is denoted by some list.
-/

namespace Nominal

open Core

abbrev Swap (A : Type*) := A × A
abbrev LPerm (A : Type*) := List (Swap A)

open Equiv

section

variable {𝔸 : Type*} [Name 𝔸]

def Swap.apply : Swap 𝔸 → 𝔸 → 𝔸
  | (a, b), c => if c = a then b
                   else if c = b then a
                     else c

def LPerm.apply : LPerm 𝔸 -> 𝔸 -> 𝔸
  | [], c => c
  | s :: sl, c => LPerm.apply sl (Swap.apply s c)


/- lemmas -/

/-- Swapping (a, b) is the same as swapping (b, a). -/
lemma Swap.apply_symm (a b : 𝔸) : Swap.apply (a, b) = Swap.apply (b, a) := by
  ext c
  by_cases h₁ : c = a
  · subst h₁
    simp [Swap.apply, eq_comm]
  · by_cases h₂ : c = b
    · subst h₂
      simp [Swap.apply, h₁]
    · simp [Swap.apply, h₁, h₂]

/-- Applying a singleton list permutation reduces to a single swap. -/
@[simp]
lemma LPerm.apply_singleton (s : Swap 𝔸) : LPerm.apply [s] = Swap.apply s := by
  ext a
  simp [LPerm.apply]

/-- Applying a swap twice yields the original value (swaps are involutions). -/
@[simp]
lemma Swap.apply_involutive (s : Swap 𝔸) (a : 𝔸) : Swap.apply s (Swap.apply s a) = a := by
  simp [Swap.apply]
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
lemma Swap.apply_self (a c : 𝔸) : Swap.apply (a, a) c = c := by
   by_cases h : c = a <;> simp [Swap.apply, h]

/-- Applying swap (a, b) to a yields b. -/
@[simp]
lemma Swap.apply_left (a b : 𝔸) : Swap.apply (a, b) a = b := by
  simp [Swap.apply]

/-- Applying swap (a, b) to b yields a. -/
@[simp]
lemma Swap.apply_right (a b : 𝔸) : Swap.apply (a, b) b = a := by
  simp [Swap.apply]

/-- A swap leaves names other than a and b unchanged. -/
lemma Swap.apply_other (a b c : 𝔸) (ha : c ≠ a) (hb : c ≠ b) : Swap.apply (a, b) c = c := by
  simp only [Swap.apply]
  split
  · exfalso
    trivial
  · trivial

/-- Swap application is injective (follows from involutivity). -/
lemma Swap.apply_injective (s : Swap 𝔸) : Function.Injective (Swap.apply s) := by
  intro a1 a2 h
  have h' := congrArg (Swap.apply s) h
  simp [Swap.apply_involutive] at h'
  trivial
  
/-- Swap application is surjective (the swap itself provides preimages). -/
lemma Swap.apply_surjective (s : Swap 𝔸) : Function.Surjective (Swap.apply s) := by
  intro y
  use (Swap.apply s y)
  rw [Swap.apply_involutive]

/-- Applying the empty permutation is the identity. -/
@[simp]
lemma LPerm.apply_nil (c : 𝔸) : LPerm.apply [] c = c := by
  simp [LPerm.apply]

/-- Applying a cons permutation unfolds to applying the head swap then the tail. -/
@[simp]
lemma LPerm.apply_cons (s : Swap 𝔸) (p : LPerm 𝔸) (a : 𝔸) :
    LPerm.apply (s :: p) a = LPerm.apply p (Swap.apply s a) := by
  simp [LPerm.apply]

/-- Applying concatenated permutations is the composition of their applications. -/
lemma LPerm.apply_append (p q : LPerm 𝔸) (a : 𝔸) :
    LPerm.apply (p ++ q) a = LPerm.apply q (LPerm.apply p a) := by
  induction p generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append]
    rw [LPerm.apply_cons]
    rw [ih]
    rw [LPerm.apply_cons]

/-- Left inverse: reverse · p = id -/
lemma LPerm.apply_reverse_left (p : LPerm 𝔸) (a : 𝔸) :
    LPerm.apply (List.reverse p) (LPerm.apply p a) = a := by
  induction p generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [LPerm.apply_cons]
    simp [List.reverse_cons, LPerm.apply_append, ih]

/-- Right inverse: p · reverse = id -/
lemma LPerm.apply_reverse_right (p : LPerm 𝔸) (a : 𝔸) :
    LPerm.apply p (LPerm.apply (List.reverse p) a) = a := by
  have h := LPerm.apply_reverse_left (List.reverse p) a
  simp only [List.reverse_reverse] at h
  exact h

/-- List permutation application is injective (follows from reverse being its inverse). -/
lemma LPerm.apply_injective (p : LPerm 𝔸) : Function.Injective (LPerm.apply p) := by
  intro a1 a2 h
  have h' := congrArg (LPerm.apply p.reverse) h
  simp [LPerm.apply_reverse_left] at h'
  trivial

/-- List permutation application is surjective (the reverse provides preimages). -/
lemma LPerm.apply_surjective (p : LPerm 𝔸) : Function.Surjective (LPerm.apply p) := by
  intro y
  use (LPerm.apply p.reverse y)
  have := LPerm.apply_reverse_left (p := p.reverse) (a := y)
  simpa [List.reverse_reverse]

lemma LPerm.apply_eq_self_iff_eq_reverse_apply (a : 𝔸) (π : LPerm 𝔸) :
    LPerm.apply π a = a ↔ a = LPerm.apply (List.reverse π) a := by
  constructor
  · intro h
    have h := congrArg (LPerm.apply π.reverse) h
    simp [LPerm.apply_reverse_left] at h
    trivial
  · intro h
    have h := congrArg (LPerm.apply π) h
    simp [LPerm.apply_reverse_right] at h
    trivial

/-- Swap-conjugation: applying `π` after a swap `(b, a)` is the same as applying the swap of
    the permuted atoms `(π b, π a)` after `π`. -/
lemma LPerm.apply_swap_conjugate (π : LPerm 𝔸) (a b c : 𝔸) :
    LPerm.apply π (Swap.apply (b, a) c) =
      Swap.apply (LPerm.apply π b, LPerm.apply π a) (LPerm.apply π c) := by
  by_cases hcb : c = b
  · subst hcb
    rw [Swap.apply_left, Swap.apply_left]
  · by_cases hca : c = a
    · subst hca
      rw [Swap.apply_right, Swap.apply_right]
    · have hπcb : LPerm.apply π c ≠ LPerm.apply π b := by
        intro heq
        exact hcb (LPerm.apply_injective π heq)
      have hπca : LPerm.apply π c ≠ LPerm.apply π a := by
        intro heq
        exact hca (LPerm.apply_injective π heq)
      rw [Swap.apply_other _ _ _ hcb hca,
          Swap.apply_other _ _ _ hπcb hπca]

end

/-! ### Atoms of a permutation and the difference set `ds π π'` -/

variable {𝔸 : Type*} [Name 𝔸]

def LPerm.atoms [Name 𝔸] : LPerm 𝔸 → Finset 𝔸
   | []           => ∅
   | (a, b) :: π  => {a, b} ∪ LPerm.atoms π

/-- Difference set: {n | π·n ≠ π'·n} -/
def ds [Name 𝔸] (π π' : LPerm 𝔸) : Finset 𝔸 :=
  (LPerm.atoms π ∪ LPerm.atoms π').filter fun n =>
    LPerm.apply π n ≠ LPerm.apply π' n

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
lemma LPerm.apply_not_mem_atoms (π : LPerm 𝔸) (a : 𝔸) (h : a ∉ LPerm.atoms π) :
    LPerm.apply π a = a := by
  induction π with
  | nil => simp [LPerm.apply]
  | cons s ps ih =>
    rcases s with ⟨x, y⟩
    simp only [LPerm.atoms, Finset.mem_union] at h
    push_neg at h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    rw [LPerm.apply_cons]
    rcases h with ⟨⟨hax, hay⟩, h⟩
    rw [Swap.apply_other]
    · exact ih h
    · exact hax
    · exact hay

lemma ds_perm_swap (σ σ' π : LPerm 𝔸) :
    ds (σ ++ π) σ' = ds σ (σ' ++ π.reverse) := by
  ext n
  simp only [ds, Finset.mem_filter, Finset.mem_union, ne_eq,
             LPerm.atoms_append, LPerm.atoms_reverse, LPerm.apply_append]
  constructor
  · rintro ⟨hmem, hne⟩
    refine ⟨?_, fun heq => hne ?_⟩
    · rcases hmem with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · rw [heq, LPerm.apply_reverse_right]
  · rintro ⟨hmem, hne⟩
    refine ⟨?_, fun heq => hne ?_⟩
    · rcases hmem with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    · rw [← heq, LPerm.apply_reverse_left]

lemma ds_trans (π₁ π₂ π₃ : LPerm 𝔸) :
    ∀ n, n ∈ ds π₁ π₃ → n ∈ ds π₁ π₂ ∨ n ∈ ds π₂ π₃ := by
  intro n hn
  simp only [ds, Finset.mem_filter, Finset.mem_union, ne_eq] at hn ⊢
  obtain ⟨hmem, hne⟩ := hn
  by_cases hc : LPerm.apply π₁ n = LPerm.apply π₂ n
  · right
    refine ⟨?_, fun heq => hne (hc.trans heq)⟩
    by_cases h2 : n ∈ π₂.atoms
    · exact Or.inl h2
    · right
      by_contra h3
      apply hne
      rw [hc, LPerm.apply_not_mem_atoms π₂ n h2, LPerm.apply_not_mem_atoms π₃ n h3]
  · left
    refine ⟨?_, hc⟩
    by_cases h1 : n ∈ π₁.atoms
    · exact Or.inl h1
    · right
      by_contra h2
      apply hc
      rw [LPerm.apply_not_mem_atoms π₁ n h1, LPerm.apply_not_mem_atoms π₂ n h2]

lemma ds_append (σ σ' π : LPerm 𝔸) :
    ds σ σ' = ds (σ ++ π) (σ' ++ π) := by
  ext n
  simp only [ds, Finset.mem_filter, Finset.mem_union, LPerm.atoms_append,
             LPerm.apply_append, ne_eq]
  constructor
  · rintro ⟨hmem, hne⟩
    refine ⟨?_, fun h => hne (LPerm.apply_injective π h)⟩
    rcases hmem with (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
  · rintro ⟨hmem, hne⟩
    replace hne : LPerm.apply σ n ≠ LPerm.apply σ' n := fun h => hne (by rw [h])
    rcases hmem with (h | h) | h
    · exact ⟨Or.inl h, hne⟩
    · refine ⟨?_, hne⟩
      by_contra hnot
      push_neg at hnot
      apply hne
      rw [LPerm.apply_not_mem_atoms σ n hnot.1, LPerm.apply_not_mem_atoms σ' n hnot.2]
    · rcases h with h | h
      · exact ⟨Or.inr h, hne⟩
      · refine ⟨?_, hne⟩
        by_contra hnot
        push_neg at hnot
        apply hne
        rw [LPerm.apply_not_mem_atoms σ n hnot.1,
            LPerm.apply_not_mem_atoms σ' n hnot.2]

/-- Swap-conjugation at the LPerm level: `[(b,a)] ++ π` and `π ++ [(π b, π a)]` apply
    identically to every atom, so their difference set is empty. -/
lemma ds_swap_conjugate (π : LPerm 𝔸) (a b : 𝔸) :
    ds ([(b, a)] ++ π) (π ++ [(LPerm.apply π b, LPerm.apply π a)]) = ∅ := by
  have hpw : ∀ n, LPerm.apply ([(b, a)] ++ π) n
      = LPerm.apply (π ++ [(LPerm.apply π b, LPerm.apply π a)]) n := by
    intro n
    rw [LPerm.apply_append, LPerm.apply_append]
    simp only [LPerm.apply_cons, LPerm.apply_nil]
    exact LPerm.apply_swap_conjugate π a b n
  ext n
  simp only [ds, Finset.mem_filter, Finset.mem_union, ne_eq, Finset.notMem_empty, iff_false,
             not_and, not_not]
  intro _
  exact hpw n

/-- Key consequence of `ds π π' = ∅`: the two permutations act identically on every atom. -/
lemma LPerm.apply_eq_of_ds_empty (π π' : LPerm 𝔸) (h : ds π π' = ∅) (a : 𝔸) :
    LPerm.apply π a = LPerm.apply π' a := by
  by_contra hne
  have : a ∈ ds π π' := by
    simp only [ds, Finset.mem_filter, Finset.mem_union, ne_eq]
    refine ⟨?_, hne⟩
    by_contra hnot
    push_neg at hnot
    apply hne
    rw [LPerm.apply_not_mem_atoms π a hnot.1, LPerm.apply_not_mem_atoms π' a hnot.2]
  rw [h] at this
  simp only [Finset.notMem_empty] at this

lemma LPerm.apply_reverse_eq_of_ds_empty (π π' : LPerm 𝔸) (h : ds π π' = ∅) (a : 𝔸) :
    LPerm.apply π.reverse a = LPerm.apply π'.reverse a := by
  have h1 := LPerm.apply_eq_of_ds_empty π π' h (LPerm.apply π.reverse a)
  rw [LPerm.apply_reverse_right] at h1
  have h2 := congrArg (LPerm.apply π'.reverse) h1
  rw [LPerm.apply_reverse_left] at h2
  exact h2.symm

lemma ds_append_eq_of_ds_empty (σ τ π π' : LPerm 𝔸) (h : ds π π' = ∅) :
    ds (σ ++ π) τ = ds (σ ++ π') τ := by
  ext n
  simp only [ds, Finset.mem_filter, Finset.mem_union, ne_eq,
             LPerm.atoms_append, LPerm.apply_append]
  have hpw : LPerm.apply π (LPerm.apply σ n) = LPerm.apply π' (LPerm.apply σ n) :=
    LPerm.apply_eq_of_ds_empty π π' h _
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
            rw [LPerm.apply_not_mem_atoms σ n hσ',
                LPerm.apply_not_mem_atoms π' n hπ',
                LPerm.apply_not_mem_atoms τ n hτ']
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
            rw [LPerm.apply_not_mem_atoms σ n hσ',
                LPerm.apply_not_mem_atoms π n hπ,
                LPerm.apply_not_mem_atoms τ n hτ'] at *
            exact hpw.symm
    · exact Or.inr hτ

lemma ds_reverse_nil (π : LPerm 𝔸) : ds (π ++ π.reverse) [] = ∅ := by
  simp only [ds, LPerm.apply_nil, ne_eq, LPerm.atoms_append, LPerm.atoms_reverse,
             Finset.union_idempotent, Finset.filter_eq_empty_iff, Finset.mem_union,
             Decidable.not_not]
  intro n hn
  simp [LPerm.apply_append, LPerm.apply_reverse_left]

lemma ds_swap_symm (a b : 𝔸) : ds [(a,b)] [(b,a)] = ∅ := by
  simp only [ds, LPerm.apply_cons, LPerm.apply_nil, ne_eq, Finset.filter_eq_empty_iff,
             Finset.mem_union, Decidable.not_not]
  intro n hn
  simp [Swap.apply_symm]

lemma LPerm.apply_eq_iff_not_mem_ds (a : 𝔸) (π π' : LPerm 𝔸) :
    LPerm.apply π a = LPerm.apply π' a ↔ a ∉ ds π π' := by
  constructor
  · intro h
    simp only [ds, ne_eq, Finset.mem_filter, Finset.mem_union, not_and, Decidable.not_not]
    intro hmem
    exact h
  · intro h
    simp only [ds, ne_eq, Finset.mem_filter, Finset.mem_union, not_and, Decidable.not_not] at h
    by_cases ha : a ∈ π.atoms ∨ a ∈ π'.atoms
    · exact h ha                                                                                                                                    
    · push_neg at ha
      rw [LPerm.apply_not_mem_atoms _ _ ha.1, LPerm.apply_not_mem_atoms _ _ ha.2]

lemma ds_append_swap_sub (π π' : LPerm 𝔸) (b : 𝔸) (a : 𝔸) (hab : a ≠ b) :
    a ∈ ds (π ++ [(LPerm.apply π' b, LPerm.apply π b)]) π' → a ∈ ds π π' := by
  simp only [ds, LPerm.atoms_append, Finset.union_assoc, Finset.mem_filter, Finset.mem_union, and_imp]
  intro h h'
  constructor
  · have hmem : a ∈ (π ++ [(LPerm.apply π' b, LPerm.apply π b)]).atoms ∨ a ∈ π'.atoms := by
      by_contra hnot
      push_neg at hnot
      exact h' (by rw [LPerm.apply_not_mem_atoms _ _ hnot.1, LPerm.apply_not_mem_atoms _ _ hnot.2])
    by_contra hnot
    push_neg at hnot
    apply h'
    rw [LPerm.apply_append, LPerm.apply_not_mem_atoms _ _ hnot.1, LPerm.apply_not_mem_atoms _ _ hnot.2]
    simp only [LPerm.apply_cons, LPerm.apply_nil]
    rw [Swap.apply_other]
    · intro heq; exact hab (by
        rw [← LPerm.apply_reverse_left π' b, ← heq,
            LPerm.apply_not_mem_atoms _ _ (LPerm.atoms_reverse π' ▸ hnot.2)])
    · intro heq; exact hab (by
        rw [← LPerm.apply_reverse_left π b, ← heq,
            LPerm.apply_not_mem_atoms _ _ (LPerm.atoms_reverse π ▸ hnot.1)]) 
  · intro heq
    apply h'
    rw [LPerm.apply_append, heq]
    simp only [LPerm.apply_cons, LPerm.apply_nil]
    rw [Swap.apply_other]
    · intro h; exact hab (LPerm.apply_injective π' h) 
    · intro h; exact hab (LPerm.apply_injective π (h.symm ▸ heq))

/-- Computable list of atoms in a permutation. -/
def LPerm.atomsList : LPerm 𝔸 → List 𝔸
  | []           => []
  | (a, b) :: ps => a :: b :: LPerm.atomsList ps

/-- Computable difference list (may contain duplicates). -/
def dsList (π π' : LPerm 𝔸) : List 𝔸 :=
  (LPerm.atomsList π ++ LPerm.atomsList π').filter fun n =>
    LPerm.apply π n ≠ LPerm.apply π' n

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

lemma Swap.apply_mem (b c a : 𝔸) : Swap.apply (b, c) a ∈ ({a, b, c} : Finset 𝔸) := by
  simp only [Swap.apply]
  split_ifs <;> simp

/-- A permutation sends an atom to itself or to one of its own atoms. -/
lemma LPerm.apply_mem_insert_atoms (π : LPerm 𝔸) (a : 𝔸) :
    LPerm.apply π a ∈ insert a (LPerm.atoms π) := by
  induction π generalizing a with
  | nil => simp [LPerm.apply_nil]
  | cons s π ih =>
    obtain ⟨b, c⟩ := s
    rw [LPerm.apply_cons]
    have h1 := ih (Swap.apply (b, c) a)
    have h2 := Swap.apply_mem b c a
    simp only [LPerm.atoms, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at h1 h2 ⊢
    rcases h1 with h1 | h1
    · rw [h1]; tauto
    · exact Or.inr (Or.inr h1)

/-! ### List permutations as finite permutations -/

section FinitePerm

variable {𝔸 : Type*} [Name 𝔸]

/-- The permutation of atoms a list of swaps denotes: the product of its swaps, head applied
    first. -/
def LPerm.toPerm : LPerm 𝔸 → Equiv.Perm 𝔸
  | [] => 1
  | (a, b) :: π => LPerm.toPerm π * Equiv.swap a b

lemma LPerm.toPerm_apply (π : LPerm 𝔸) (a : 𝔸) : LPerm.toPerm π a = LPerm.apply π a := by
  induction π generalizing a with
  | nil => rfl
  | cons s π ih =>
    obtain ⟨b, c⟩ := s
    rw [LPerm.toPerm, Equiv.Perm.mul_apply, ih, LPerm.apply_cons, Equiv.swap_apply_def]
    rfl

lemma LPerm.toPerm_append (π π' : LPerm 𝔸) :
    LPerm.toPerm (π ++ π') = LPerm.toPerm π' * LPerm.toPerm π := by
  ext a
  simp only [LPerm.toPerm_apply, Equiv.Perm.mul_apply, LPerm.apply_append]

lemma LPerm.toPerm_mem (π : LPerm 𝔸) : LPerm.toPerm π ∈ FinitePerm 𝔸 := by
  induction π with
  | nil => exact (FinitePerm 𝔸).one_mem
  | cons s π ih => exact (FinitePerm 𝔸).mul_mem ih (FinitePerm.swap_finite s.1 s.2)

/-- A list of swaps as a finite permutation. -/
def LPerm.toFinitePerm (π : LPerm 𝔸) : FinitePerm 𝔸 := ⟨LPerm.toPerm π, LPerm.toPerm_mem π⟩

@[simp] lemma LPerm.toFinitePerm_apply (π : LPerm 𝔸) (a : 𝔸) :
    LPerm.toFinitePerm π a = LPerm.apply π a :=
  LPerm.toPerm_apply π a

lemma LPerm.toFinitePerm_eq_iff {π π' : LPerm 𝔸} :
    LPerm.toFinitePerm π = LPerm.toFinitePerm π' ↔ ∀ a, LPerm.apply π a = LPerm.apply π' a := by
  refine ⟨fun h a => ?_, fun h => FinitePerm.ext fun a => ?_⟩
  · rw [← LPerm.toFinitePerm_apply, h, LPerm.toFinitePerm_apply]
  · rw [LPerm.toFinitePerm_apply, LPerm.toFinitePerm_apply, h]

@[simp] lemma LPerm.toFinitePerm_nil : LPerm.toFinitePerm ([] : LPerm 𝔸) = 1 := rfl

/-- Concatenation is composition, the first list applied first. -/
@[simp] lemma LPerm.toFinitePerm_append (π π' : LPerm 𝔸) :
    LPerm.toFinitePerm (π ++ π') = LPerm.toFinitePerm π' * LPerm.toFinitePerm π :=
  FinitePerm.ext fun a => by
    simp only [LPerm.toFinitePerm_apply, FinitePerm.mul_apply, LPerm.apply_append]

/-- Reversing a list inverts the permutation. -/
@[simp] lemma LPerm.toFinitePerm_reverse (π : LPerm 𝔸) :
    LPerm.toFinitePerm π.reverse = (LPerm.toFinitePerm π)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← LPerm.toFinitePerm_append]
  exact FinitePerm.ext fun a => by
    rw [LPerm.toFinitePerm_apply, LPerm.apply_append, LPerm.apply_reverse_left]
    rfl

/-- Every finite permutation is denoted by some list of swaps. -/
lemma LPerm.toFinitePerm_surjective : Function.Surjective (LPerm.toFinitePerm (𝔸 := 𝔸)) := by
  intro ρ
  obtain ⟨l, hl, hprod⟩ := FinitePerm.swap_factorization ρ
  suffices h : ∃ π : LPerm 𝔸, LPerm.toPerm π = l.prod by
    obtain ⟨π, hπ⟩ := h
    exact ⟨π, FinitePerm.coe_injective (hπ.trans hprod)⟩
  clear hprod
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons σ l ih =>
    obtain ⟨π, hπ⟩ := ih fun τ hτ => hl τ (List.mem_cons_of_mem _ hτ)
    obtain ⟨x, y, _, rfl⟩ := hl σ List.mem_cons_self
    exact ⟨π ++ [(x, y)], by rw [LPerm.toPerm_append, hπ, List.prod_cons]; simp [LPerm.toPerm]⟩

end FinitePerm

end Nominal
