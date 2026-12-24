import Nominal.Syntax.AlphaEquiv.Basic

/-!
# α-equivalence under permutations

## Main results

* `alphaEquiv_permute_left_ds_empty`, `alphaEquiv_permute_right_ds_empty`: two permutations with
  `ds π π' = ∅` can replace each other on either side of `≈α`.
* `alphaEquiv_equivariance`: `Γ ⊢ s ≈α t` iff `Γ ⊢ π · s ≈α π · t`.
* `alphaEquiv_invariance`: `Γ ⊢ π · t ≈α π' · t` iff every atom of `ds π π'` is fresh for `t`.
* `ntm.alphaEquiv_size`: α-equivalent terms have the same size.
-/

namespace Nominal

open Core

variable {F X 𝔸 : Type*} [DecidableEq F] [DecidableEq X] [Name 𝔸]

mutual
/-- If `π` and `π'` agree on all atoms (empty difference set), permuting the left-hand side
    by either gives the same α-equivalence judgement. -/
  theorem alphaEquiv_permute_left_ds_empty (Γ : Context 𝔸 X) (s t : ntm F X 𝔸) (π π' : LPerm 𝔸)
      (h : ds π π' = ∅) :
      (Γ ⊢ ntm.permute π s ≈α t) = (Γ ⊢ ntm.permute π' s ≈α t) := by
    match s, t with
    | ntm.atm a, ntm.atm b =>
      simp [ntm.permute, alphaEquiv, LPerm.apply_eq_of_ds_empty π π' h]

    | ntm.mvar σ x, ntm.mvar σ' y =>
      simp only [ntm.permute, alphaEquiv, Bool.decide_and]
      congr
      rw [ds_append_eq_of_ds_empty σ σ' π π' h]

    | ntm.fapp f ss, ntm.fapp g ts =>
      simp only [ntm.permute, alphaEquiv]
      rw [alphaEquivList_permute_left_ds_empty Γ ss ts π π' h]

    | ntm.abs a s', ntm.abs b t' =>
      simp only [ntm.permute, alphaEquiv, Bool.decide_and, Bool.decide_eq_true]
      rw [LPerm.apply_eq_of_ds_empty π π' h]
      split_ifs with hcase
      · apply alphaEquiv_permute_left_ds_empty Γ s' t' π π'
        exact h
      · rw [ntm.permute_append, ntm.permute_append]
        rw [alphaEquiv_permute_left_ds_empty Γ s' t' (π ++ [(b, LPerm.apply π' a)]) (π' ++ [(b, LPerm.apply π' a)])]
        · rw [fresh_permute_ds_empty Γ b s' π π' h]
        rw [<- ds_append]
        exact h

    | ntm.atm _, ntm.mvar _ _
    | ntm.atm _, ntm.fapp _ _
    | ntm.atm _, ntm.abs _ _
    | ntm.mvar _ _, ntm.atm _
    | ntm.mvar _ _, ntm.fapp _ _
    | ntm.mvar _ _, ntm.abs _ _
    | ntm.fapp _ _, ntm.atm _
    | ntm.fapp _ _, ntm.mvar _ _
    | ntm.fapp _ _, ntm.abs _ _
    | ntm.abs _ _, ntm.atm _
    | ntm.abs _ _, ntm.mvar _ _
    | ntm.abs _ _, ntm.fapp _ _ =>
      simp [ntm.permute, alphaEquiv]

  theorem alphaEquivList_permute_left_ds_empty (Γ : Context 𝔸 X) (ss ts : List (ntm F X 𝔸))
      (π π' : LPerm 𝔸) (h : ds π π' = ∅) :
      alphaEquivList Γ (ss.map (ntm.permute π)) ts =
        alphaEquivList Γ (ss.map (ntm.permute π')) ts := by
    match ss, ts with
    | [], [] => simp [alphaEquivList]
    | [], _ :: _ => simp [alphaEquivList]
    | _ :: _, [] => simp [alphaEquivList]
    | s :: ss', t :: ts' =>
      simp only [List.map_cons, alphaEquivList]
      rw [alphaEquiv_permute_left_ds_empty Γ s t π π' h,
          alphaEquivList_permute_left_ds_empty Γ ss' ts' π π' h]
end

mutual
/-- If `π` and `π'` agree on all atoms, permuting the right-hand side by either gives the same
    α-equivalence judgement. -/
  theorem alphaEquiv_permute_right_ds_empty (Γ : Context 𝔸 X) (s t : ntm F X 𝔸) (π π' : LPerm 𝔸)
      (h : ds π π' = ∅) :
      (Γ ⊢ s ≈α ntm.permute π t) = (Γ ⊢ s ≈α ntm.permute π' t) := by
    match s, t with
    | ntm.atm a, ntm.atm b =>
      simp [ntm.permute, alphaEquiv, LPerm.apply_eq_of_ds_empty π π' h]

    | ntm.mvar σ x, ntm.mvar σ' y =>
      simp only [ntm.permute, alphaEquiv, Bool.decide_and]
      congr
      rw [ds_comm σ (σ' ++ π), ds_comm σ (σ' ++ π')]
      rw [ds_append_eq_of_ds_empty σ' σ π π' h]

    | ntm.fapp f ss, ntm.fapp g ts =>
      simp only [ntm.permute, alphaEquiv]
      rw [alphaEquivList_permute_right_ds_empty Γ ss ts π π' h]

    | ntm.abs a s', ntm.abs b t' =>
      simp only [ntm.permute, alphaEquiv, Bool.decide_and, Bool.decide_eq_true]
      rw [LPerm.apply_eq_of_ds_empty π π' h]
      split_ifs with hcase
      · apply alphaEquiv_permute_right_ds_empty Γ s' t' π π'
        exact h
      · rw [alphaEquiv_permute_right_ds_empty Γ (ntm.permute [(LPerm.apply π' b, a)] s') t' π π' h]

    | ntm.atm _, ntm.mvar _ _
    | ntm.atm _, ntm.fapp _ _
    | ntm.atm _, ntm.abs _ _
    | ntm.mvar _ _, ntm.atm _
    | ntm.mvar _ _, ntm.fapp _ _
    | ntm.mvar _ _, ntm.abs _ _
    | ntm.fapp _ _, ntm.atm _
    | ntm.fapp _ _, ntm.mvar _ _
    | ntm.fapp _ _, ntm.abs _ _
    | ntm.abs _ _, ntm.atm _
    | ntm.abs _ _, ntm.mvar _ _
    | ntm.abs _ _, ntm.fapp _ _ =>
      simp [ntm.permute, alphaEquiv]

  theorem alphaEquivList_permute_right_ds_empty (Γ : Context 𝔸 X) (ss ts : List (ntm F X 𝔸))
      (π π' : LPerm 𝔸) (h : ds π π' = ∅) :
      alphaEquivList Γ ss (ts.map (ntm.permute π)) =
        alphaEquivList Γ ss (ts.map (ntm.permute π')) := by
    match ss, ts with
    | [], [] => simp [alphaEquivList]
    | [], _ :: _ => simp [alphaEquivList]
    | _ :: _, [] => simp [alphaEquivList]
    | s :: ss', t :: ts' =>
      simp only [List.map_cons, alphaEquivList]
      rw [alphaEquiv_permute_right_ds_empty Γ s t π π' h,
          alphaEquivList_permute_right_ds_empty Γ ss' ts' π π' h]
end

mutual
  lemma alphaEquiv_permute_left_eq (Γ : Context 𝔸 X) (s t : ntm F X 𝔸) (π : LPerm 𝔸) :
      (Γ ⊢ (s.permute π) ≈α t) = (Γ ⊢ s ≈α (t.permute π.reverse)) := by

    match s, t with
    | ntm.atm a, ntm.atm b =>
      simp only [ntm.permute, alphaEquiv, decide_eq_decide]
      constructor
      · intro h; rw [← h, LPerm.apply_reverse_left]
      · intro h; rw [h, LPerm.apply_reverse_right]

    | ntm.mvar σ x, ntm.mvar σ' y =>
      simp only [ntm.permute, alphaEquiv, Bool.decide_and]
      congr 1
      rw [ds_perm_swap]

    | ntm.fapp f ss, ntm.fapp g ts =>
      simp only [ntm.permute, alphaEquiv]
      rw [alphaEquivList_permute_left_eq Γ ss ts π]

    | ntm.abs a s', ntm.abs b t' =>
      simp only [ntm.permute, alphaEquiv]
      have hcond : (LPerm.apply π a = b) ↔ (a = LPerm.apply π.reverse b) := by
        constructor
        · intro h; rw [← h, LPerm.apply_reverse_left]
        · intro h; rw [h, LPerm.apply_reverse_right]
      by_cases hcase : LPerm.apply π a = b
      · have hcase' : a = LPerm.apply π.reverse b := hcond.mp hcase
        rw [if_pos hcase, if_pos hcase']
        exact alphaEquiv_permute_left_eq Γ s' t' π
      · have hcase' : a ≠ LPerm.apply π.reverse b := fun h => hcase (hcond.mpr h)
        rw [if_neg hcase, if_neg hcase']
        rw [ntm.permute_append]
        rw [alphaEquiv_permute_left_eq Γ s' t' (π ++ [(b, LPerm.apply π a)])]
        simp only [List.reverse_append, List.reverse_singleton]
        rw [alphaEquiv_permute_left_eq Γ s' (ntm.permute π.reverse t') [(LPerm.apply π.reverse b, a)]]
        simp only [List.reverse_singleton, ntm.permute_append]
        have hds :
            ds ([(b, LPerm.apply π a)] ++ π.reverse)
               (π.reverse ++ [(LPerm.apply π.reverse b, a)]) = ∅ := by
          have := ds_swap_conjugate π.reverse (LPerm.apply π a) b
          simp only [LPerm.apply_reverse_left] at this
          exact this
        rw [alphaEquiv_permute_right_ds_empty Γ s' t' _ _ hds]
        simp only [Bool.decide_and]
        rw [fresh_equivariance Γ (LPerm.apply π.reverse b) s' π]
        simp only [LPerm.apply_reverse_right]

    | ntm.atm _, ntm.mvar _ _
    | ntm.atm _, ntm.fapp _ _
    | ntm.atm _, ntm.abs _ _
    | ntm.mvar _ _, ntm.atm _
    | ntm.mvar _ _, ntm.fapp _ _
    | ntm.mvar _ _, ntm.abs _ _
    | ntm.fapp _ _, ntm.atm _
    | ntm.fapp _ _, ntm.mvar _ _
    | ntm.fapp _ _, ntm.abs _ _
    | ntm.abs _ _, ntm.atm _
    | ntm.abs _ _, ntm.mvar _ _
    | ntm.abs _ _, ntm.fapp _ _ =>
      simp [ntm.permute, alphaEquiv]

  lemma alphaEquivList_permute_left_eq (Γ : Context 𝔸 X) (ss ts : List (ntm F X 𝔸)) (π : LPerm 𝔸) :
      alphaEquivList Γ (ss.map (ntm.permute π)) ts =
        alphaEquivList Γ ss (ts.map (ntm.permute π.reverse)) := by
    match ss, ts with
    | [], [] => simp [alphaEquivList]
    | [], _ :: _ => simp [alphaEquivList]
    | _ :: _, [] => simp [alphaEquivList]
    | s :: ss', t :: ts' =>
      simp only [List.map_cons, alphaEquivList]
      rw [alphaEquiv_permute_left_eq Γ s t π, alphaEquivList_permute_left_eq Γ ss' ts' π]
end

/-- α-equivalence is equivariant: permuting both the atom and the term preserves α-equivalence. -/
theorem alphaEquiv_equivariance (Γ : Context 𝔸 X) (s t : ntm F X 𝔸) (π : LPerm 𝔸) :
    (Γ ⊢ s ≈α t) = (Γ ⊢ s.permute π ≈α t.permute π) := by
  rw [alphaEquiv_permute_left_eq]
  rw [ntm.permute_append]
  have hds : ds (π ++ π.reverse) [] = ∅ := by simp [ds_reverse_nil]
  simp [alphaEquiv_permute_right_ds_empty Γ s t (π ++ List.reverse π) [] hds]
  simp [ntm.permute_nil]

mutual
  theorem alphaEquiv_invariance_mp (Γ : Context 𝔸 X) (t : ntm F X 𝔸) (π π' : LPerm 𝔸) :
      (∀ a ∈ ds π π', (Γ ⊢ a # t) = true) ->
        (Γ ⊢ ntm.permute π t ≈α ntm.permute π' t) = true := by
    match t with
    | ntm.atm b =>
      simp only [fresh, ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true,
                 decide_eq_false_iff_not, Finset.forall_mem_not_eq', ntm.permute, alphaEquiv,
                 decide_eq_true_eq]
      intro h
      exact (LPerm.apply_eq_iff_not_mem_ds b π π').mpr h

    | ntm.mvar σ x =>
      simp only [fresh, decide_eq_true_eq, ntm.permute, alphaEquiv, true_and]
      intro h n hn
      have hne : LPerm.apply π (LPerm.apply σ n) ≠ LPerm.apply π' (LPerm.apply σ n) := by
        simp only [ds, Finset.mem_filter, LPerm.apply_append] at hn
        exact hn.2
      have hσn_ds : LPerm.apply σ n ∈ ds π π' := by
        simp only [ds, Finset.mem_filter, Finset.mem_union]
        exact ⟨by_contra fun h => hne (by push_neg at h; rw [LPerm.apply_not_mem_atoms _ _ h.1, LPerm.apply_not_mem_atoms _ _ h.2]), hne⟩
      have := h _ hσn_ds
      rwa [LPerm.apply_reverse_left] at this

    | ntm.fapp f ts =>
      simp only [fresh, ntm.permute, alphaEquiv, true_and, Bool.decide_eq_true]
      intro h
      exact alphaEquivList_invariance_mp Γ ts π π' h

    | ntm.abs b t =>
      simp only [fresh, Bool.decide_or, Bool.decide_eq_true, Bool.or_eq_true, decide_eq_true_eq,
                 ntm.permute, alphaEquiv, Bool.decide_and, Bool.ite_eq_true_distrib,
                 Bool.and_eq_true]
      intro h
      split_ifs with heq
      · have hb_not_ds : b ∉ ds π π' := by
          exact (LPerm.apply_eq_iff_not_mem_ds b π π').mp heq
        exact alphaEquiv_invariance_mp Γ t π π' (fun a ha => by
            rcases h a ha with rfl | hfresh
            · exact absurd ha hb_not_ds
            · exact hfresh)
      · constructor
        · rw [ntm.permute_append]
          apply alphaEquiv_invariance_mp Γ t (π ++ [(LPerm.apply π' b, LPerm.apply π b)]) π'
          intro a ha
          by_cases hab : a = b
          · subst hab
            exfalso
            have : LPerm.apply (π ++ [(LPerm.apply π' a, LPerm.apply π a)]) a = LPerm.apply π' a := by
              simp [LPerm.apply_append, Swap.apply_right]
            exact absurd ha ((LPerm.apply_eq_iff_not_mem_ds a _ π').mp this)
          · have hads : a ∈ ds π π' := ds_append_swap_sub π π' b a hab ha
            exact (h a hads).resolve_left hab
        · rw [fresh_equivariance Γ (LPerm.apply π' b) (ntm.permute π t) π.reverse]
          simp only [ntm.permute_append]
          have hnil : ds (π ++ π.reverse) [] = ∅ := by
            simp [ds_reverse_nil]
          rw [fresh_permute_ds_empty Γ (LPerm.apply (List.reverse π) (LPerm.apply π' b)) t (π ++ π.reverse) [] hnil]
          simp only [ntm.permute_nil]
          set c := LPerm.apply π.reverse (LPerm.apply π' b)
          have hcb : c ≠ b := by
            intro heq'
            apply heq
            have := congrArg (LPerm.apply π) heq'
            rw [← this]
            simp [c]
            simp [LPerm.apply_reverse_right]
          have hc_ds : c ∈ ds π π' := by
            by_contra h_not
            have heq1 : LPerm.apply π c = LPerm.apply π' b := by simp [c, LPerm.apply_reverse_right]
            have heq2 : LPerm.apply π c = LPerm.apply π' c := (LPerm.apply_eq_iff_not_mem_ds c π π').mpr h_not
            exact hcb (LPerm.apply_injective π' (heq1 ▸ heq2).symm)
          rcases h c hc_ds with hceqb | hfresh
          · exact absurd hceqb hcb
          · exact hfresh

  theorem alphaEquivList_invariance_mp (Γ : Context 𝔸 X) (ts : List (ntm F X 𝔸)) (π π' : LPerm 𝔸) :
      (∀ a ∈ ds π π', freshList Γ a ts = true) ->
        alphaEquivList Γ (ts.map (ntm.permute π)) (ts.map (ntm.permute π')) = true := by
    match ts with
    | [] => simp [alphaEquivList]
    | t :: ts' =>
      intro h
      simp only [freshList, Bool.decide_and, Bool.decide_eq_true, Bool.and_eq_true] at h
      simp only [List.map_cons, alphaEquivList, Bool.decide_and, Bool.decide_eq_true,
                 Bool.and_eq_true]
      have h1 : ∀ a ∈ ds π π', (Γ ⊢ a # t) = true := fun a ha => (h a ha).1
      have h2 : ∀ a ∈ ds π π', freshList Γ a ts' = true := fun a ha => (h a ha).2
      exact ⟨alphaEquiv_invariance_mp Γ t π π' h1, alphaEquivList_invariance_mp Γ ts' π π' h2⟩

end

mutual
  theorem alphaEquiv_invariance_mpr (Γ : Context 𝔸 X) (t : ntm F X 𝔸) (π π' : LPerm 𝔸) :
       (Γ ⊢ ntm.permute π t ≈α ntm.permute π' t) = true ->
        (∀ a ∈ ds π π', (Γ ⊢ a # t) = true) := by
    match t with
    | ntm.atm b =>
      simp only [ntm.permute, alphaEquiv, decide_eq_true_eq, fresh, ne_eq, decide_not,
                 Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
                 Finset.forall_mem_not_eq']
      intro h
      exact (LPerm.apply_eq_iff_not_mem_ds b π π').mp h

    | ntm.mvar σ x =>
      simp only [ntm.permute, alphaEquiv, true_and, decide_eq_true_eq, fresh]
      intro h a ha
      have hne : LPerm.apply π a ≠ LPerm.apply π' a := by
        simp only [ds, Finset.mem_filter] at ha; exact ha.2
      apply h
      simp only [ds, Finset.mem_filter, Finset.mem_union, LPerm.atoms_append, LPerm.apply_append, ne_eq]
      refine ⟨?_, by rw [LPerm.apply_reverse_right]; exact hne⟩
      by_contra hnot
      push_neg at hnot
      have hσ_fix := LPerm.apply_not_mem_atoms σ _ hnot.1.1
      have hπ_fix := LPerm.apply_not_mem_atoms π _ hnot.1.2
      have hπ'_fix := LPerm.apply_not_mem_atoms π' _ hnot.2.2
      have hrev : LPerm.apply σ.reverse a = a := by
        have := LPerm.apply_reverse_right σ a; rw [hσ_fix] at this; exact this
      rw [hrev] at hπ_fix hπ'_fix
      exact hne (hπ_fix.trans hπ'_fix.symm)

    | ntm.fapp f ts =>
      simp only [ntm.permute, alphaEquiv, true_and, Bool.decide_eq_true, fresh]
      intro h
      exact alphaEquivList_invariance_mpr Γ ts π π' h

    | ntm.abs b t =>
      simp only [ntm.permute, alphaEquiv, Bool.decide_and, Bool.decide_eq_true,
                 Bool.ite_eq_true_distrib, Bool.and_eq_true, fresh, Bool.decide_or, Bool.or_eq_true,
                 decide_eq_true_eq]
      intro h
      by_cases hcase : LPerm.apply π b = LPerm.apply π' b
      · simp only [hcase, ↓reduceIte] at h
        intro a
        by_cases hab : a = b
        · subst hab
          simp
        · simp only [hab, false_or]
          intro hads
          exact alphaEquiv_invariance_mpr Γ t π π' h a hads
      · simp only [hcase, ↓reduceIte] at h
        intro a
        by_cases hab : a = b
        · subst hab
          simp
        · simp only [hab, false_or]
          intro hads
          by_cases hpa : LPerm.apply π a = LPerm.apply π' b
          · have key : LPerm.apply π.reverse (LPerm.apply π' b) = a := by
              rw [← hpa, LPerm.apply_reverse_left]
            rw [← key, fresh_equivariance Γ _ t π, LPerm.apply_reverse_right]
            exact h.2
          · have hpb : LPerm.apply π a ≠ LPerm.apply π b := by
              intro h; exact hab (LPerm.apply_injective π h)
            have h1 := h.1
            rw [ntm.permute_append] at h1
            have hmpr := alphaEquiv_invariance_mpr Γ t (π ++ [(LPerm.apply π' b, LPerm.apply π b)]) π' h1
            apply hmpr
            simp only [ds, Finset.mem_filter, Finset.mem_union, LPerm.atoms_append,
                     LPerm.apply_append, ne_eq]
            constructor
            · by_contra hnot
              push_neg at hnot
              have hne := (Finset.mem_filter.mp (show a ∈ _ from hads)).2
              exact hne (by
                rw [LPerm.apply_not_mem_atoms _ _ hnot.1.1,
                    LPerm.apply_not_mem_atoms _ _ hnot.2])
            · simp only [LPerm.apply_cons, LPerm.apply_nil]
              rw [Swap.apply_other _ _ _ hpa hpb]
              exact (Finset.mem_filter.mp (show a ∈ _ from hads)).2

  theorem alphaEquivList_invariance_mpr (Γ : Context 𝔸 X) (ts : List (ntm F X 𝔸)) (π π' : LPerm 𝔸) :
      alphaEquivList Γ (ts.map (ntm.permute π)) (ts.map (ntm.permute π')) = true ->
      (∀ a ∈ ds π π', freshList Γ a ts = true) := by
    match ts with
    | [] => simp [freshList]
    | t :: ts' =>
      intro h
      simp only [freshList, Bool.decide_and, Bool.decide_eq_true, Bool.and_eq_true]
      simp only [List.map_cons, alphaEquivList, Bool.decide_and, Bool.decide_eq_true,
                 Bool.and_eq_true] at h
      obtain ⟨h, hlist⟩ := h
      simp only [imp_and, forall_and]
      constructor
      · exact alphaEquiv_invariance_mpr Γ t π π' h
      · exact alphaEquivList_invariance_mpr Γ ts' π π' hlist
end

/-- (Invariance of ≈α under the action of permutations), full iff statement. -/
theorem alphaEquiv_invariance (Γ : Context 𝔸 X) (s : ntm F X 𝔸) (π π' : LPerm 𝔸) :
    (∀ a ∈ ds π π', (Γ ⊢ a # s) = true) ↔
      (Γ ⊢ ntm.permute π s ≈α ntm.permute π' s) = true := by
  constructor
  · exact alphaEquiv_invariance_mp Γ s π π'
  · exact alphaEquiv_invariance_mpr Γ s π π'

/-! ### A permutation followed by its inverse -/

/-- π.reverse ++ π acts as identity on atoms, so permuting a term by it gives
    an α-equivalent term. -/
lemma ntm.alphaEquiv_permute_reverse_permute_self (Γ : Context 𝔸 X)
    (t : ntm F X 𝔸) (π : LPerm 𝔸) :
    (Γ ⊢ (t.permute π.reverse).permute π ≈α t) = true := by
  have h1 : (t.permute π.reverse).permute π = t.permute (π.reverse ++ π) :=
    ntm.permute_append t π.reverse π
  rw [h1]
  have h2 : t = t.permute [] := (ntm.permute_nil t).symm
  rw (config := { occs := .pos [2] }) [h2]
  apply alphaEquiv_invariance_mp
  intro n hn
  exfalso
  simp only [ds, Finset.mem_filter] at hn
  obtain ⟨_, hne⟩ := hn
  apply hne
  rw [LPerm.apply_append, LPerm.apply_reverse_right]
  rfl

/-- Applying `π` then `π.reverse` is α-equivalent to identity. -/
lemma ntm.alphaEquiv_permute_permute_reverse_self (Γ : Context 𝔸 X)
    (t : ntm F X 𝔸) (π : LPerm 𝔸) :
    (Γ ⊢ (t.permute π).permute π.reverse ≈α t) = true := by
  have := ntm.alphaEquiv_permute_reverse_permute_self Γ t π.reverse
  rw [List.reverse_reverse] at this
  exact this

/-! ### α-equivalent terms have the same size -/

mutual
  /-- α-equivalent terms have the same size. -/
  lemma ntm.alphaEquiv_size (Γ : Context 𝔸 X) (s t : ntm F X 𝔸)
      (h : (Γ ⊢ s ≈α t) = true) : ntmSize s = ntmSize t := by
    match s, t with
    | .atm _, .atm _ => rfl
    | .mvar _ _, .mvar _ _ => rfl
    | .fapp _ ss, .fapp _ ts =>
        simp only [alphaEquiv, decide_eq_true_eq] at h
        obtain ⟨_, hL⟩ := h
        simp only [ntmSize]
        rw [ntm.alphaEquivList_sizeList Γ ss ts hL]
    | .abs a s', .abs b t' =>
        simp only [alphaEquiv] at h
        by_cases hab : a = b
        · subst hab
          rw [if_pos rfl] at h
          simp only [ntmSize]
          rw [ntm.alphaEquiv_size Γ s' t' h]
        · rw [if_neg hab] at h
          simp only [decide_eq_true_eq] at h
          obtain ⟨hperm, _⟩ := h
          have := ntm.alphaEquiv_size Γ (s'.permute [(b, a)]) t' hperm
          rw [ntmSize_permute] at this
          simp only [ntmSize]
          rw [this]
    | .atm _, .mvar _ _ | .atm _, .fapp _ _ | .atm _, .abs _ _
    | .mvar _ _, .atm _ | .mvar _ _, .fapp _ _ | .mvar _ _, .abs _ _
    | .fapp _ _, .atm _ | .fapp _ _, .mvar _ _ | .fapp _ _, .abs _ _
    | .abs _ _, .atm _ | .abs _ _, .mvar _ _ | .abs _ _, .fapp _ _ =>
        simp [alphaEquiv] at h

  lemma ntm.alphaEquivList_sizeList (Γ : Context 𝔸 X)
      (ss ts : List (ntm F X 𝔸)) (h : alphaEquivList Γ ss ts = true) :
      ntmSize.ntmSizeList ss = ntmSize.ntmSizeList ts := by
    match ss, ts with
    | [], []   => rfl
    | [], _ :: _ | _ :: _, [] => simp [alphaEquivList] at h
    | s :: ss', t :: ts' =>
        simp only [alphaEquivList, Bool.decide_and, Bool.decide_eq_true, Bool.and_eq_true] at h
        simp only [ntmSize.ntmSizeList]
        rw [ntm.alphaEquiv_size Γ s t h.1, ntm.alphaEquivList_sizeList Γ ss' ts' h.2]
end

end Nominal
