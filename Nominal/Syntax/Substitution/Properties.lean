import Nominal.Syntax.Substitution.Basic
import Nominal.Syntax.Problems.Basic
import Nominal.Syntax.AlphaEquiv

namespace Nominal

open Core

variable {F X 𝔸 : Type*} [DecidableEq F] [DecidableEq X] [Name 𝔸]

/-- Idempotency lifts from bare metavariables to all terms. -/
lemma ntm.subst_idempotent {σ : Subst F X 𝔸} (hσ : σ.IsIdempotent) (t : ntm F X 𝔸) :
    (t.subst σ).subst σ = t.subst σ := by
  match t with
  | .atm a => simp
  | .mvar π x =>
    rw [ntm.subst_mvar, ntm.subst_permute, ← hσ x]
  | .fapp f ts =>
    simp only [ntm.subst_fapp, List.map_map]
    congr 1
    apply List.map_congr_left
    intro u _
    exact ntm.subst_idempotent hσ u
  | .abs b t' =>
    simp only [ntm.subst_abs]
    rw [ntm.subst_idempotent hσ t']


mutual
  /-- Lemma 22(a): freshness preserved by substitution. -/
  lemma ntm.fresh_subst (Γ Γ' : Context 𝔸 X) (σ : Subst F X 𝔸) (a : 𝔸) (t : ntm F X 𝔸)
      (hctx : ∀ p ∈ Γ, (Γ' ⊢ p.1 # (ntm.mvar (F := F) [] p.2).subst σ) = true)
      (h : (Γ ⊢ a # t) = true) :
      (Γ' ⊢ a # t.subst σ) = true := by
    match t with
    | .atm b =>
      simp only [ntm.subst_atm, fresh_atm] at h ⊢
      exact h
    | .mvar π y => 
      simp only [fresh, decide_eq_true_eq] at h
      have hkey := hctx ⟨LPermApply π.reverse a, y⟩ h
      simp at hkey
      rw [ntm.subst_mvar]
      conv_lhs => rw [show a = LPermApply π (LPermApply π.reverse a)
                          from (LPermApply_reverse_right π a).symm]
      rw [← fresh_equivariance]
      exact hkey
    | .fapp f ts =>
      simp only [ntm.subst_fapp, fresh] at h ⊢
      exact ntm.freshList_subst Γ Γ' σ a ts hctx h

    | .abs b t =>
      rw [ntm.subst_abs]
      simp [fresh] at h ⊢
      rcases h with hab | ht
      · left; exact hab
      · right; exact ntm.fresh_subst Γ Γ' σ a t hctx ht
      
  lemma ntm.freshList_subst (Γ Γ' : Context 𝔸 X) (σ : Subst F X 𝔸) (a : 𝔸)
      (ts : List (ntm F X 𝔸))
      (hctx : ∀ p ∈ Γ, (Γ' ⊢ p.1 # (ntm.mvar (F := F) [] p.2).subst σ) = true)
      (h : freshList Γ a ts = true) :
      freshList Γ' a (ts.map (·.subst σ)) = true := by
    match ts with
    | [] => simp [freshList]
    | hd :: tl =>
      simp [List.map_cons, freshList] at h ⊢
      obtain ⟨hhd, htl⟩ := h
      exact ⟨ntm.fresh_subst Γ Γ' σ a hd hctx hhd,
             ntm.freshList_subst Γ Γ' σ a tl hctx htl⟩
end

mutual
lemma ntm.alphaEquiv_of_perm_fresh (Γ : Context 𝔸 X) (π π' : LPerm 𝔸) (t : ntm F X 𝔸)
    (h : ∀ n ∈ ds π π', (Γ ⊢ n # t) = true) :
    (Γ ⊢ t.permute π ≈α t.permute π') = true := by
  match t with
  | .atm a =>
    simp [permute, alphaEquiv, fresh] at h ⊢
    by_contra hne
    simp [ds] at h
    push_neg at hne
    by_cases hmem : a ∈ LPerm.atoms π ∪ LPerm.atoms π'
    · simp at hmem
      exact hne (h hmem)
    · rw [Finset.mem_union, not_or] at hmem
      exact hne ((LPermApply_not_mem_atoms π a hmem.1).trans
               (LPermApply_not_mem_atoms π' a hmem.2).symm)
  | .mvar σ x =>
    simp only [ntm.permute, alphaEquiv, beq_self_eq_true, decide_eq_true_eq, true_and]
    intro m hm
    simp only [ds, Finset.mem_filter, Finset.mem_union] at hm
    obtain ⟨_, hmne⟩ := hm
    have hπn : LPermApply π (LPermApply σ m) ≠ LPermApply π' (LPermApply σ m) := by
      rw [← LPermApply_append, ← LPermApply_append]; exact hmne
    have hnds : LPermApply σ m ∈ ds π π' := by
      simp only [ds, Finset.mem_filter, Finset.mem_union]
      refine ⟨?_, hπn⟩
      by_contra hnat
      rw [not_or] at hnat
      exact hπn ((LPermApply_not_mem_atoms π _ hnat.1).trans
                 (LPermApply_not_mem_atoms π' _ hnat.2).symm)
    have hh := h _ hnds
    simp only [fresh, LPermApply_reverse_left] at hh
    exact of_decide_eq_true hh
  | .fapp f ts =>
    simp only [ntm.permute, alphaEquiv, beq_self_eq_true, decide_eq_true_eq, true_and]
    exact ntm.alphaEquivList_of_perm_fresh Γ π π' ts (fun n hn => by
      have := h n hn; simpa only [fresh] using this)
  | .abs a t' =>
    simp only [ntm.permute, alphaEquiv]
    by_cases hpa : LPermApply π a = LPermApply π' a
    · rw [if_pos hpa]
      apply ntm.alphaEquiv_of_perm_fresh
      intro n hn
      have hh := h n hn
      simp only [fresh, Bool.or_eq_true, decide_eq_true_eq] at hh
      rcases hh with rfl | hh
      · exfalso; simp only [ds, Finset.mem_filter] at hn; exact hn.2 hpa
      · exact hh
    · rw [if_neg hpa, decide_eq_true_eq]
      refine ⟨?_, ?_⟩
      · -- Part 1: alphaEquiv (permute swap ∘ permute π) (permute π') via recursion.
        rw [ntm.permute_append]
        apply ntm.alphaEquiv_of_perm_fresh
        intro n hn
        have hnne : LPermApply (π ++ [(LPermApply π' a, LPermApply π a)]) n
            ≠ LPermApply π' n := by
          simp only [ds, Finset.mem_filter] at hn; exact hn.2
        rw [LPermApply_append, LPermApply_singleton] at hnne
        have hna : n ≠ a := by
          rintro rfl
          exact hnne (by rw [swapApply_right])
        have hpn : LPermApply π n ≠ LPermApply π' n := by
          by_cases hp1 : LPermApply π n = LPermApply π' a
          · rw [hp1]; intro heq; exact hna (LPermApply_injective π' heq).symm
          · have hp2 : LPermApply π n ≠ LPermApply π a := fun heq =>
              hna (LPermApply_injective π heq)
            rwa [swapApply_other _ _ _ hp1 hp2] at hnne
        have hnds : n ∈ ds π π' := by
          simp only [ds, Finset.mem_filter, Finset.mem_union]
          refine ⟨?_, hpn⟩
          by_contra hc; rw [not_or] at hc
          exact hpn ((LPermApply_not_mem_atoms π n hc.1).trans
                     (LPermApply_not_mem_atoms π' n hc.2).symm)
        have hf := h n hnds
        simp only [fresh, Bool.or_eq_true, decide_eq_true_eq] at hf
        rcases hf with rfl | hf
        · exact absurd rfl hna
        · exact hf
      · -- Part 2: π'·a is fresh for t'.permute π, via the witness c = π⁻¹·(π'·a).
        have hc : LPermApply π.reverse (LPermApply π' a) ≠ a := by
          intro heq
          apply hpa
          have h2 := congrArg (LPermApply π) heq
          rw [LPermApply_reverse_right] at h2
          exact h2.symm
        have hπc : LPermApply π (LPermApply π.reverse (LPermApply π' a)) = LPermApply π' a :=
          LPermApply_reverse_right π _
        have hpc : LPermApply π (LPermApply π.reverse (LPermApply π' a))
            ≠ LPermApply π' (LPermApply π.reverse (LPermApply π' a)) := by
          rw [hπc]; intro heq; exact hc (LPermApply_injective π' heq).symm
        have hcds : LPermApply π.reverse (LPermApply π' a) ∈ ds π π' := by
          simp only [ds, Finset.mem_filter, Finset.mem_union]
          refine ⟨?_, hpc⟩
          by_contra hcc; rw [not_or] at hcc
          exact hpc ((LPermApply_not_mem_atoms π _ hcc.1).trans
                     (LPermApply_not_mem_atoms π' _ hcc.2).symm)
        have hf := h _ hcds
        simp only [fresh, Bool.or_eq_true, decide_eq_true_eq] at hf
        rcases hf with hca | hf
        · exact absurd hca hc
        · rw [fresh_equivariance Γ _ t' π, hπc] at hf
          exact hf

lemma ntm.alphaEquivList_of_perm_fresh (Γ : Context 𝔸 X) (π π' : LPerm 𝔸) :
    ∀ (ts : List (ntm F X 𝔸)), (∀ n ∈ ds π π', freshList Γ n ts = true) →
      alphaEquivList Γ (ts.map (·.permute π)) (ts.map (·.permute π')) = true
  | [], _ => by simp [alphaEquivList]
  | t :: ts', h => by
      simp only [List.map_cons, alphaEquivList, decide_eq_true_eq]
      refine ⟨ntm.alphaEquiv_of_perm_fresh Γ π π' t (fun n hn => ?_),
              ntm.alphaEquivList_of_perm_fresh Γ π π' ts' (fun n hn => ?_)⟩
      · have := h n hn; simp only [freshList, decide_eq_true_eq] at this; exact this.1
      · have := h n hn; simp only [freshList, decide_eq_true_eq] at this; exact this.2
end


mutual
  /-- Lemma 22(b): alpha-equivalence preserved by substitution. -/
  lemma ntm.alphaEquiv_subst (Γ Γ' : Context 𝔸 X) (σ : Subst F X 𝔸) (s t : ntm F X 𝔸)
      (hctx : ∀ p ∈ Γ, (Γ' ⊢ p.1 # (ntm.mvar (F := F) [] p.2).subst σ) = true)
      (h : (Γ ⊢ s ≈α t) = true) :
      (Γ' ⊢ s.subst σ ≈α t.subst σ) = true := by
    match s, t with
    | .atm a, .atm b =>
      simp [ntm.subst_atm, alphaEquiv] at h ⊢
      exact h
    | .mvar π x, .mvar π' y =>
      simp only [alphaEquiv, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hxy, hds⟩ := h
      subst hxy
      rw [ntm.subst_mvar π, ntm.subst_mvar π']
      apply ntm.alphaEquiv_of_perm_fresh
      intro n hn
      exact hctx ⟨n, x⟩ (hds n hn)
    | .fapp f ss, .fapp g ts =>
      simp [alphaEquiv] at h
      obtain ⟨hfg, hlist⟩ := h
      subst hfg
      simp [ntm.subst_fapp, alphaEquiv]
      exact ntm.alphaEquivList_subst Γ Γ' σ ss ts hctx hlist
    | .abs a s', .abs b t' =>
      simp only [ntm.subst_abs, alphaEquiv] at h ⊢
      by_cases hab : a = b
      · simp only [if_pos hab] at h ⊢
        exact ntm.alphaEquiv_subst Γ Γ' σ s' t' hctx h
      · simp [if_neg hab] at h ⊢
        obtain ⟨haα, hbs⟩ := h
        refine ⟨?_, ntm.fresh_subst Γ Γ' σ b s' hctx hbs⟩
        have := ntm.alphaEquiv_subst Γ Γ' σ (s'.permute [(b, a)]) t' hctx haα
        rwa [ntm.subst_permute] at this
    
    | .atm _, .mvar _ _ | .atm _, .fapp _ _ | .atm _, .abs _ _
    | .mvar _ _, .atm _ | .mvar _ _, .fapp _ _ | .mvar _ _, .abs _ _
    | .fapp _ _, .atm _ | .fapp _ _, .mvar _ _ | .fapp _ _, .abs _ _
    | .abs _ _, .atm _ | .abs _ _, .mvar _ _ | .abs _ _, .fapp _ _ =>
      simp [alphaEquiv] at h

  lemma ntm.alphaEquivList_subst (Γ Γ' : Context 𝔸 X) (σ : Subst F X 𝔸)
      (ss ts : List (ntm F X 𝔸))
      (hctx : ∀ p ∈ Γ, (Γ' ⊢ p.1 # (ntm.mvar (F := F) [] p.2).subst σ) = true)
      (h : alphaEquivList Γ ss ts = true) :
      alphaEquivList Γ' (ss.map (·.subst σ)) (ts.map (·.subst σ)) = true := by
    match ss, ts with
    | [], [] => simp [alphaEquivList]
    | [], _ :: _ | _ :: _, [] => simp [alphaEquivList] at h
    | s :: ss', t :: ts' =>
      simp [List.map_cons, alphaEquivList] at h ⊢
      obtain ⟨hst, hsts⟩ := h
      exact ⟨ntm.alphaEquiv_subst Γ Γ' σ s t hctx hst,
             ntm.alphaEquivList_subst Γ Γ' σ ss' ts' hctx hsts⟩
end

/-- Lemma 22 (general): problem derivability preserved by substitution. -/
lemma Problem.entails_subst (Γ Γ' : Context 𝔸 X) (σ : Subst F X 𝔸) (P : Problem F X 𝔸)
    (hctx : ∀ p ∈ Γ, (Γ' ⊢ p.1 # (ntm.mvar (F := F) [] p.2).subst σ) = true)
    (h : Problem.Entails Γ P) :
    Problem.Entails Γ' (P.applySubst σ) := by
  match P with
  | [] => simp [applySubst, Entails]
  | P :: Ps =>
    simp [applySubst, Entails] at h ⊢ 
    obtain ⟨hP, hPs⟩ := h
    refine ⟨?_, fun c hc => ?_⟩
    · cases P with
      | fresh a t =>
        simp [Constraint.Entails, Constraint.applySubst] at hP ⊢
        exact ntm.fresh_subst Γ Γ' σ a t hctx hP
      | alpha s t =>
        simp [Constraint.Entails, Constraint.applySubst] at hP ⊢
        exact ntm.alphaEquiv_subst Γ Γ' σ s t hctx hP
    · have hc' := hPs c hc
      cases c with
      | fresh a t =>
        simp [Constraint.Entails, Constraint.applySubst] at hc' ⊢
        exact ntm.fresh_subst Γ Γ' σ a t hctx hc'
      | alpha s t =>
        simp [Constraint.Entails, Constraint.applySubst] at hc' ⊢
        exact ntm.alphaEquiv_subst Γ Γ' σ s t hctx hc'

/-- `x ∉ dom σ ↔ σ.lookup x = none`. -/
lemma Subst.lookup_eq_none_iff_not_mem_dom (σ : Subst F X 𝔸) (x : X) :
    Subst.lookup σ x = none ↔ x ∉ Subst.dom σ := by
  induction σ with
  | nil => simp [Subst.lookup]
  | cons p σ' ih =>
      obtain ⟨Y, s⟩ := p
      simp only [Subst.lookup_cons, Subst.dom_cons, Finset.mem_insert, not_or]
      by_cases hxY : x = Y
      · subst hxY; simp
      · rw [if_neg hxY, ih]; simp only [hxY, not_false_iff, true_and]

@[simp] lemma Subst.dom_normalize (σ : Subst F X 𝔸) :
    (σ.normalize).dom = σ.dom := by
  simp only [Subst.normalize, Subst.dom, List.map_map]
  congr 1

/-- `(normalize σ).lookupSim x = (mvar [] x).subst σ`. -/
lemma Subst.lookupSim_normalize (σ : Subst F X 𝔸) (x : X) :
    (σ.normalize).lookupSim x = (ntm.mvar (F := F) [] x).subst σ := by
  unfold Subst.lookupSim Subst.normalize
  rw [List.find?_map]
  simp only [Function.comp_def]
  cases hf : σ.find? (fun p => p.1 == x) with
  | none =>
      simp only [Option.map_none, Option.elim_none]
      have hnd : x ∉ σ.dom := by
        rw [Subst.dom, List.mem_toFinset, List.mem_map]
        rintro ⟨p, hp, hpx⟩
        have := List.find?_eq_none.mp hf p hp
        simp only [beq_iff_eq] at this
        exact this hpx
      have hnone : Subst.lookup σ x = none :=
        (Subst.lookup_eq_none_iff_not_mem_dom σ x).mpr hnd
      rw [ntm.subst_mvar_nil, hnone]; rfl
  | some p =>
      simp only [Option.map_some, Option.elim_some]
      have hpx : p.1 = x := by
        have := List.find?_some hf
        simpa using this
      rw [hpx]

/-! ### Lookup and reduced substitutions -/

/-- `Subst.lookup` (recursive) agrees with `Subst.lookupSim` (`find?`-based). -/
lemma Subst.lookup_getD_eq_lookupSim (ρ : Subst F X 𝔸) (x : X) :
    (Subst.lookup ρ x).getD (ntm.mvar [] x) = ρ.lookupSim x := by
  unfold Subst.lookupSim
  induction ρ with
  | nil => simp [Subst.lookup]
  | cons p ρ₀ ih =>
      obtain ⟨y, s⟩ := p
      rw [Subst.lookup_cons, List.find?_cons]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hyx : (y == x) = false := by
          simp only [beq_eq_false_iff_ne]; exact fun h => hxy h.symm
        rw [if_neg hxy, hyx, ih]

/-- Auxiliary: if every element satisfying `P` also satisfies `Q`, then filtering
    by `Q` first does not change `find? P`. -/
private lemma find?_and_of_imp {α : Type*} {P Q : α → Bool} :
    ∀ {L : List α}, (∀ a ∈ L, P a → Q a) →
      L.find? (fun a => P a && Q a) = L.find? P
  | [], _ => rfl
  | a :: L₀, h => by
      simp only [List.find?_cons]
      by_cases hp : P a = true
      · have hq : Q a = true := h a (by simp) hp
        simp [hp, hq]
      · simp only [hp, Bool.false_and]
        exact find?_and_of_imp (fun a' ha' => h a' (by simp [ha']))

/-- A binding is *trivial* when it maps its variable to itself (`x ↦ x`). -/
def Subst.isTrivialBinding (p : X × ntm F X 𝔸) : Bool :=
  match p.2 with
  | .mvar [] y => decide (y = p.1)
  | _          => false

lemma Subst.not_isTrivial_iff {p : X × ntm F X 𝔸} :
    (!Subst.isTrivialBinding p) = true ↔ p.2 ≠ ntm.mvar [] p.1 := by
  obtain ⟨y0, t0⟩ := p
  simp only [Subst.isTrivialBinding]
  cases t0 with
  | atm _ => simp
  | fapp _ _ => simp
  | abs _ _ => simp
  | mvar π z =>
      cases π with
      | nil => simp [decide_eq_false_iff_not, ntm.mvar.injEq]
      | cons b π' => simp [ntm.mvar.injEq]

/-- The reduction of `σ`: simultaneous normalisation with trivial
    self-bindings removed. -/
def Subst.reduce (σ : Subst F X 𝔸) : Subst F X 𝔸 :=
  σ.normalize.filter (fun p => !Subst.isTrivialBinding p)

/-- The reduction looks up each variable to its full image `x.subst θ`. -/
lemma Subst.lookupSim_reduce (θ : Subst F X 𝔸) (x : X) :
    θ.reduce.lookupSim x = (ntm.mvar (F := F) [] x).subst θ := by
  have hn := Subst.lookupSim_normalize θ x
  unfold Subst.lookupSim at hn ⊢
  unfold Subst.reduce
  rw [List.find?_filter]
  by_cases hx : (ntm.mvar (F := F) [] x).subst θ = ntm.mvar [] x
  · have hnone : θ.normalize.find?
        (fun a => decide (((!Subst.isTrivialBinding a) = true) ∧ ((a.1 == x) = true)))
        = none := by
      rw [List.find?_eq_none]
      intro p hp
      simp only [decide_eq_true_eq, beq_iff_eq, not_and]
      intro hnt hpx
      have hne := Subst.not_isTrivial_iff.mp hnt
      simp only [Subst.normalize, List.mem_map] at hp
      obtain ⟨q, _, rfl⟩ := hp
      simp only at hpx
      exact hne (by rw [hpx, hx])
    rw [hnone, Option.elim_none, hx]
  · have himp : ∀ a ∈ θ.normalize, (a.1 == x) = true → (!Subst.isTrivialBinding a) = true := by
      intro a ha hax
      simp only [beq_iff_eq] at hax
      apply Subst.not_isTrivial_iff.mpr
      simp only [Subst.normalize, List.mem_map] at ha
      obtain ⟨q, _, rfl⟩ := ha
      simp only at hax ⊢
      rwa [hax]
    have hcomm : (fun a : X × ntm F X 𝔸 =>
          decide (((!Subst.isTrivialBinding a) = true) ∧ ((a.1 == x) = true)))
        = (fun a : X × ntm F X 𝔸 => (a.1 == x) && (!Subst.isTrivialBinding a)) := by
      funext a
      cases hb : (!Subst.isTrivialBinding a) <;> cases hc : (a.1 == x) <;> simp
    rw [hcomm, find?_and_of_imp himp, hn]

/-- `t.subst θ = t.subst θ.reduce` (both simultaneous; no hypothesis on θ). -/
lemma Subst.subst_eq_reduce (θ : Subst F X 𝔸) :
    ∀ t : ntm F X 𝔸, t.subst θ = t.subst θ.reduce
  | .atm a => by simp [ntm.subst_atm]
  | .mvar π y => by
      conv_rhs => rw [ntm.subst_mvar, ntm.subst_mvar_nil, Subst.lookup_getD_eq_lookupSim,
                      Subst.lookupSim_reduce, ← ntm.subst_mvar]
  | .fapp f ts => by
      rw [ntm.subst_fapp, ntm.subst_fapp]
      congr 1
      exact List.map_congr_left (fun t _ => Subst.subst_eq_reduce θ t)
  | .abs a t => by rw [ntm.subst_abs, ntm.subst_abs, Subst.subst_eq_reduce θ t]

/-! ### α-equivalence and substitution -/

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
  apply ntm.alphaEquiv_of_perm_fresh
  intro n hn
  exfalso
  simp only [ds, Finset.mem_filter] at hn
  obtain ⟨_, hne⟩ := hn
  apply hne
  rw [LPermApply_append, LPermApply_reverse_right]
  rfl

mutual
  /-- If `u.subst θ ≈α (.mvar [] x).subst θ` in Δ, then for any term `t`,
      applying `[(x, u)]` before `θ` gives an α-equivalent result to `θ` alone. -/
  lemma alphaEquiv_applyOne_subst (Δ : Context 𝔸 X) (θ : Subst F X 𝔸)
      (x : X) (u : ntm F X 𝔸)
      (hu : (Δ ⊢ u.subst θ ≈α (ntm.mvar (F := F) [] x).subst θ) = true) :
      ∀ t : ntm F X 𝔸,
        (Δ ⊢ (t.applyOne x u).subst θ ≈α t.subst θ) = true
    | .atm a => by
        simp only [ntm.applyOne]; exact alphaEquiv_refl _ _
    | .mvar π y => by
        simp only [ntm.applyOne]
        by_cases hxy : y = x
        · subst hxy
          rw [if_pos rfl, ntm.subst_permute, ntm.subst_mvar]
          exact alphaEquiv_permute_congr Δ _ _ π hu
        · rw [if_neg hxy]
          exact alphaEquiv_refl _ _
    | .fapp f ts => by
        simp only [ntm.applyOne, ntm.subst_fapp, alphaEquiv, decide_eq_true_eq,
                   true_and, List.map_map]
        exact alphaEquivList_applyOne_subst Δ θ x u hu ts
    | .abs a t' => by
        simp only [ntm.applyOne, ntm.subst_abs, alphaEquiv, if_pos rfl]
        exact alphaEquiv_applyOne_subst Δ θ x u hu t'

  lemma alphaEquivList_applyOne_subst (Δ : Context 𝔸 X) (θ : Subst F X 𝔸)
      (x : X) (u : ntm F X 𝔸)
      (hu : (Δ ⊢ u.subst θ ≈α (ntm.mvar (F := F) [] x).subst θ) = true) :
      ∀ ts : List (ntm F X 𝔸),
        alphaEquivList Δ (ts.map (fun t => (t.applyOne x u).subst θ))
                         (ts.map (·.subst θ)) = true
    | [] => by simp [alphaEquivList]
    | t :: ts' => by
        simp only [List.map_cons, alphaEquivList, decide_eq_true_eq]
        exact ⟨alphaEquiv_applyOne_subst Δ θ x u hu t,
               alphaEquivList_applyOne_subst Δ θ x u hu ts'⟩
end

mutual
  /-- Pointwise congruence: if `ρ₁` and `ρ₂` agree up to `≈α` in `Δ` on every
      bare metavariable, they agree on every term. -/
  lemma ntm.alphaEquiv_subst_pointwise (Δ : Context 𝔸 X) (ρ₁ ρ₂ : Subst F X 𝔸)
      (h : ∀ y : X, (Δ ⊢ (ntm.mvar (F := F) [] y).subst ρ₁
                      ≈α (ntm.mvar (F := F) [] y).subst ρ₂) = true) :
      ∀ t : ntm F X 𝔸, (Δ ⊢ t.subst ρ₁ ≈α t.subst ρ₂) = true
    | .atm a => by simp only [ntm.subst_atm]; exact alphaEquiv_refl _ _
    | .mvar π y => by
        rw [ntm.subst_mvar π y ρ₁, ntm.subst_mvar π y ρ₂]
        exact alphaEquiv_permute_congr Δ _ _ π (h y)
    | .fapp f ts => by
        simp only [ntm.subst_fapp, alphaEquiv, decide_eq_true_eq, true_and]
        exact ntm.alphaEquivList_subst_pointwise Δ ρ₁ ρ₂ h ts
    | .abs a t' => by
        simp only [ntm.subst_abs, alphaEquiv]
        exact ntm.alphaEquiv_subst_pointwise Δ ρ₁ ρ₂ h t'

  lemma ntm.alphaEquivList_subst_pointwise (Δ : Context 𝔸 X) (ρ₁ ρ₂ : Subst F X 𝔸)
      (h : ∀ y : X, (Δ ⊢ (ntm.mvar (F := F) [] y).subst ρ₁
                      ≈α (ntm.mvar (F := F) [] y).subst ρ₂) = true) :
      ∀ ts : List (ntm F X 𝔸),
        alphaEquivList Δ (ts.map (·.subst ρ₁)) (ts.map (·.subst ρ₂)) = true
    | [] => by simp [alphaEquivList]
    | t :: ts' => by
        simp only [List.map_cons, alphaEquivList, decide_eq_true_eq]
        exact ⟨ntm.alphaEquiv_subst_pointwise Δ ρ₁ ρ₂ h t,
               ntm.alphaEquivList_subst_pointwise Δ ρ₁ ρ₂ h ts'⟩
end

/-- Applying `π` then `π.reverse` is α-equivalent to identity. -/
lemma ntm.alphaEquiv_permute_permute_reverse_self (Γ : Context 𝔸 X)
    (t : ntm F X 𝔸) (π : LPerm 𝔸) :
    (Γ ⊢ (t.permute π).permute π.reverse ≈α t) = true := by
  have := ntm.alphaEquiv_permute_reverse_permute_self Γ t π.reverse
  rw [List.reverse_reverse] at this
  exact this

end Nominal
