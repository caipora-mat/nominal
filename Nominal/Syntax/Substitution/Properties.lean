import Nominal.Syntax.Substitution.Basic
import Nominal.Syntax.Problems.Basic
import Nominal.Syntax.AlphaEquiv

/-!
# Substitution, freshness and α-equivalence

## Main results

* `ntm.subst_idempotent`: an idempotent substitution is idempotent on every term.
* `ntm.fresh_subst`, `ntm.alphaEquiv_subst`, `Problem.entails_subst`: if `Γ'` entails `Γ` after
  applying `σ`, then judgments under `Γ` hold under `Γ'` after applying `σ`.
* `Subst.subst_eq_reduce`: removing trivial bindings `x ↦ x` does not change the action.
* `ntm.alphaEquiv_subst_pointwise`: substitutions that agree up to `≈α` on every metavariable
  agree on every term.
* `fresh_subst_iff_simplifyFresh_entails`, `alphaEquivList_subst_iff_zip_entails`: a judgment
  after substitution holds iff its simplified constraints hold.
-/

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
      have hkey := hctx ⟨LPerm.apply π.reverse a, y⟩ h
      simp only at hkey
      rw [ntm.subst_mvar]
      conv_lhs => rw [show a = LPerm.apply π (LPerm.apply π.reverse a)
                          from (LPerm.apply_reverse_right π a).symm]
      rw [← fresh_equivariance]
      exact hkey
    | .fapp f ts =>
      simp only [ntm.subst_fapp, fresh] at h ⊢
      exact ntm.freshList_subst Γ Γ' σ a ts hctx h

    | .abs b t =>
      rw [ntm.subst_abs]
      simp only [fresh, Bool.decide_or, Bool.decide_eq_true, Bool.or_eq_true,
                 decide_eq_true_eq] at h ⊢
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
      simp only [freshList, Bool.decide_and, Bool.decide_eq_true, Bool.and_eq_true,
                 List.map_cons] at h ⊢
      obtain ⟨hhd, htl⟩ := h
      exact ⟨ntm.fresh_subst Γ Γ' σ a hd hctx hhd,
             ntm.freshList_subst Γ Γ' σ a tl hctx htl⟩
end

mutual
  /-- Lemma 22(b): alpha-equivalence preserved by substitution. -/
  lemma ntm.alphaEquiv_subst (Γ Γ' : Context 𝔸 X) (σ : Subst F X 𝔸) (s t : ntm F X 𝔸)
      (hctx : ∀ p ∈ Γ, (Γ' ⊢ p.1 # (ntm.mvar (F := F) [] p.2).subst σ) = true)
      (h : (Γ ⊢ s ≈α t) = true) :
      (Γ' ⊢ s.subst σ ≈α t.subst σ) = true := by
    match s, t with
    | .atm a, .atm b =>
      simp only [alphaEquiv, decide_eq_true_eq, subst_atm] at h ⊢
      exact h
    | .mvar π x, .mvar π' y =>
      simp only [alphaEquiv, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hxy, hds⟩ := h
      subst hxy
      rw [ntm.subst_mvar π, ntm.subst_mvar π']
      apply alphaEquiv_invariance_mp
      intro n hn
      exact hctx ⟨n, x⟩ (hds n hn)
    | .fapp f ss, .fapp g ts =>
      simp only [alphaEquiv, Bool.decide_and, Bool.decide_eq_true, Bool.and_eq_true,
                 decide_eq_true_eq] at h
      obtain ⟨hfg, hlist⟩ := h
      subst hfg
      simp only [subst_fapp, alphaEquiv, true_and, Bool.decide_eq_true]
      exact ntm.alphaEquivList_subst Γ Γ' σ ss ts hctx hlist
    | .abs a s', .abs b t' =>
      simp only [ntm.subst_abs, alphaEquiv] at h ⊢
      by_cases hab : a = b
      · simp only [if_pos hab] at h ⊢
        exact ntm.alphaEquiv_subst Γ Γ' σ s' t' hctx h
      · simp only [Bool.decide_and, Bool.decide_eq_true, if_neg hab, Bool.and_eq_true] at h ⊢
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
      simp only [alphaEquivList, Bool.decide_and, Bool.decide_eq_true, Bool.and_eq_true,
                 List.map_cons] at h ⊢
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
    simp only [Entails, List.mem_cons, forall_eq_or_imp, applySubst, List.map_cons, List.mem_map,
               forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h ⊢
    obtain ⟨hP, hPs⟩ := h
    refine ⟨?_, fun c hc => ?_⟩
    · cases P with
      | fresh a t =>
        simp only [Constraint.Entails, Constraint.applySubst] at hP ⊢
        exact ntm.fresh_subst Γ Γ' σ a t hctx hP
      | alpha s t =>
        simp only [Constraint.Entails, Constraint.applySubst] at hP ⊢
        exact ntm.alphaEquiv_subst Γ Γ' σ s t hctx hP
    · have hc' := hPs c hc
      cases c with
      | fresh a t =>
        simp only [Constraint.Entails, Constraint.applySubst] at hc' ⊢
        exact ntm.fresh_subst Γ Γ' σ a t hctx hc'
      | alpha s t =>
        simp only [Constraint.Entails, Constraint.applySubst] at hc' ⊢
        exact ntm.alphaEquiv_subst Γ Γ' σ s t hctx hc'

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
        simp only [ntm.applyOne, ntm.subst_abs, alphaEquiv]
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

/-! ### Entailment of simplified constraints under substitution -/

/-- Pairwise entailment on `ss.zip ts` (substituted form) gives `alphaEquivList`
    on the substituted lists. -/
lemma alphaEquivList_of_zip_subst_entails (Γ : Context 𝔸 X) (σ : Subst F X 𝔸) :
    ∀ (ss ts : List (ntm F X 𝔸)),
      ss.length = ts.length →
      Problem.Entails Γ
        ((ss.zip ts).map (fun p => Constraint.alpha (p.1.subst σ) (p.2.subst σ))) →
      alphaEquivList Γ (ss.map (·.subst σ)) (ts.map (·.subst σ)) = true
  | [], [], _, _ => by simp [alphaEquivList]
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | s :: ss', t :: ts', hlen, hzip => by
    simp only [List.zip_cons_cons, List.map_cons, Problem.entails_cons] at hzip
    obtain ⟨hst, htail⟩ := hzip
    simp only [Constraint.Entails] at hst
    simp only [List.map_cons, alphaEquivList, hst, true_and,
               decide_eq_true_eq]
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    exact alphaEquivList_of_zip_subst_entails Γ σ ss' ts' hlen htail


mutual
  /-- If `simplifyFresh a t = some cs` and the substituted leaves are entailed
      by Γ, then `Γ ⊢ a # t.subst τ`. -/
  lemma fresh_subst_of_simplifyFresh_entails (Γ : Context 𝔸 X) (a : 𝔸)
      (τ : Subst F X 𝔸) :
      ∀ (t : ntm F X 𝔸) (cs : Problem F X 𝔸),
        simplifyFresh a t = some cs →
        Problem.Entails Γ (cs.applySubst τ) →
        (Γ ⊢ a # t.subst τ) = true
    | .atm b, cs, hs, _ => by
      simp only [simplifyFresh] at hs
      by_cases hab : a = b
      · rw [if_pos hab] at hs; cases hs
      · rw [if_neg hab] at hs
        simp [ntm.subst_atm, fresh_atm, hab]
    | .mvar π x, cs, hs, hcs => by
      simp only [simplifyFresh] at hs
      injection hs with hcs_eq
      subst hcs_eq
      rw [ntm.subst_mvar]
      rw [show a = LPerm.apply π (LPerm.apply π.reverse a)
            from (LPerm.apply_reverse_right π a).symm]
      rw [← fresh_equivariance]
      have hmem : Constraint.fresh (LPerm.apply π.reverse a)
          ((ntm.mvar (F := F) [] x).subst τ) ∈
          Problem.applySubst
            [Constraint.fresh (LPerm.apply π.reverse a)
              ((ntm.mvar (F := F) [] x : ntm F X 𝔸))] τ := by
        simp [Problem.applySubst, Constraint.applySubst]
      have := hcs _ hmem
      simp only [Constraint.Entails] at this
      exact this
    | .fapp _ ts, cs, hs, hcs => by
      simp only [simplifyFresh] at hs
      simp only [ntm.subst_fapp, fresh]
      exact freshList_subst_of_simplifyFreshList_entails Γ a τ ts cs hs hcs
    | .abs b t', cs, hs, hcs => by
      simp only [simplifyFresh] at hs
      split_ifs at hs with hab
      · simp [ntm.subst_abs, fresh, hab]
      · simp only [ntm.subst_abs, fresh, Bool.decide_or, Bool.decide_eq_true, Bool.or_eq_true,
                   decide_eq_true_eq]
        right
        exact fresh_subst_of_simplifyFresh_entails Γ a τ t' cs hs hcs

  lemma freshList_subst_of_simplifyFreshList_entails (Γ : Context 𝔸 X) (a : 𝔸)
      (τ : Subst F X 𝔸) :
      ∀ (ts : List (ntm F X 𝔸)) (cs : Problem F X 𝔸),
        simplifyFreshList a ts = some cs →
        Problem.Entails Γ (cs.applySubst τ) →
        freshList Γ a (ts.map (·.subst τ)) = true
    | [], cs, hs, _ => by
      simp only [simplifyFreshList] at hs
      injection hs with hcs_eq
      subst hcs_eq
      simp [freshList]
    | t :: ts', cs, hs, hcs => by
      simp only [simplifyFreshList] at hs
      cases hf : simplifyFresh a t with
      | none => rw [hf] at hs; cases hs
      | some cs₁ =>
        cases hg : simplifyFreshList a ts' with
        | none => rw [hf, hg] at hs; cases hs
        | some cs₂ =>
          rw [hf, hg] at hs
          injection hs with hcs_eq
          subst hcs_eq
          have hcs' : Problem.Entails Γ (cs₁.applySubst τ) ∧
                      Problem.Entails Γ (cs₂.applySubst τ) := by
            rw [show (cs₁ ++ cs₂).applySubst τ = cs₁.applySubst τ ++ cs₂.applySubst τ from by
                  simp [Problem.applySubst, List.map_append],
                Problem.entails_append_iff] at hcs
            exact hcs
          simp only [List.map_cons, freshList, Bool.decide_and, Bool.decide_eq_true,
                     Bool.and_eq_true]
          refine ⟨?_, ?_⟩
          · exact fresh_subst_of_simplifyFresh_entails Γ a τ t cs₁ hf hcs'.1
          · exact freshList_subst_of_simplifyFreshList_entails Γ a τ ts' cs₂ hg hcs'.2
end

mutual
  /-- Converse of `fresh_subst_of_simplifyFresh_entails`.
      If `simplifyFresh a t = some cs` and `Γ ⊢ a # t.subst τ`, then every
      constraint in `cs.applySubst τ` is entailed by `Γ`. -/
  lemma simplifyFresh_subst_imp_entails (Γ : Context 𝔸 X) (a : 𝔸) (τ : Subst F X 𝔸) :
      ∀ (t : ntm F X 𝔸) (cs : Problem F X 𝔸),
        simplifyFresh a t = some cs →
        (Γ ⊢ a # t.subst τ) = true →
        Problem.Entails Γ (cs.applySubst τ)
    | .atm b, cs, hs, _ => by
        simp only [simplifyFresh] at hs
        by_cases hab : a = b
        · rw [if_pos hab] at hs; cases hs
        · rw [if_neg hab] at hs
          injection hs with hs_eq; subst hs_eq
          exact Problem.Entails.nil
    | .mvar π x, cs, hs, hf => by
        simp only [simplifyFresh] at hs
        injection hs with hs_eq; subst hs_eq
        intro c' hc'
        simp only [Problem.applySubst, List.map_cons, List.map_nil,
                   List.mem_cons, List.not_mem_nil, or_false] at hc'
        subst hc'
        simp only [Constraint.applySubst, Constraint.Entails]
        rw [ntm.subst_mvar] at hf
        rw [fresh_equivariance Γ (LPerm.apply π.reverse a)
              ((ntm.mvar (F := F) [] x).subst τ) π,
            LPerm.apply_reverse_right]
        exact hf
    | .abs b t', cs, hs, hf => by
        simp only [simplifyFresh] at hs
        split_ifs at hs with hab
        · cases hs
          simp [Problem.applySubst, Problem.Entails.nil]
        · have hft : (Γ ⊢ a # t'.subst τ) = true := by
            simp only [ntm.subst_abs, fresh] at hf
            rw [decide_eq_true_eq] at hf
            rcases hf with rfl | h
            · exact absurd rfl hab
            · exact h
          exact simplifyFresh_subst_imp_entails Γ a τ t' cs hs hft
    | .fapp f ts, cs, hs, hf => by
        simp only [simplifyFresh] at hs
        rw [ntm.subst_fapp] at hf
        simp only [fresh] at hf
        exact simplifyFreshList_subst_imp_entails Γ a τ ts cs hs hf

  lemma simplifyFreshList_subst_imp_entails (Γ : Context 𝔸 X) (a : 𝔸) (τ : Subst F X 𝔸) :
      ∀ (ts : List (ntm F X 𝔸)) (cs : Problem F X 𝔸),
        simplifyFreshList a ts = some cs →
        freshList Γ a (ts.map (·.subst τ)) = true →
        Problem.Entails Γ (cs.applySubst τ)
    | [], cs, hs, _ => by
        simp only [simplifyFreshList] at hs; cases hs
        simp [Problem.applySubst, Problem.Entails.nil]
    | t :: ts', cs, hs, hfl => by
        simp only [simplifyFreshList] at hs
        cases hsf : simplifyFresh a t with
        | none => rw [hsf] at hs; cases hs
        | some cs₁ =>
          rw [hsf] at hs
          cases hsfl : simplifyFreshList a ts' with
          | none => rw [hsfl] at hs; cases hs
          | some cs₂ =>
            rw [hsfl] at hs; cases hs
            simp only [List.map_cons, freshList, decide_eq_true_eq] at hfl
            obtain ⟨hft, hftail⟩ := hfl
            have ih1 := simplifyFresh_subst_imp_entails Γ a τ t cs₁ hsf hft
            have ih2 := simplifyFreshList_subst_imp_entails Γ a τ ts' cs₂ hsfl hftail
            intro c' hc'
            simp only [Problem.applySubst, List.map_append, List.mem_append] at hc'
            rcases hc' with hc'' | hc''
            · exact ih1 c' hc''
            · exact ih2 c' hc''
end

/-- Converse of `alphaEquivList_of_zip_subst_entails`. -/
lemma alphaEquivList_imp_zip_entails {Γ : Context 𝔸 X} {σ : Subst F X 𝔸} :
    ∀ (ss ts : List (ntm F X 𝔸)),
      ss.length = ts.length →
      alphaEquivList Γ (ss.map (·.subst σ)) (ts.map (·.subst σ)) = true →
      Problem.Entails Γ
        ((ss.zip ts).map (fun p => Constraint.alpha (p.1.subst σ) (p.2.subst σ)))
  | [], [], _, _ => Problem.Entails.nil
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | s :: ss', t :: ts', hlen, halist => by
      simp only [List.zip_cons_cons, List.map_cons]
      simp only [List.map_cons, alphaEquivList, decide_eq_true_eq] at halist
      obtain ⟨hst, htail⟩ := halist
      rw [Problem.entails_cons]
      refine ⟨?_, ?_⟩
      · simp only [Constraint.Entails]; exact hst
      · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        exact alphaEquivList_imp_zip_entails ss' ts' hlen htail

/-- `simplifyFresh` is exact under substitution: when it succeeds, `Γ ⊢ a # tτ` holds iff
    `Γ` entails the simplified constraints after `τ`. -/
lemma fresh_subst_iff_simplifyFresh_entails (Γ : Context 𝔸 X) (a : 𝔸) (τ : Subst F X 𝔸)
    {t : ntm F X 𝔸} {cs : Problem F X 𝔸} (hs : simplifyFresh a t = some cs) :
    (Γ ⊢ a # t.subst τ) = true ↔ Problem.Entails Γ (cs.applySubst τ) :=
  ⟨simplifyFresh_subst_imp_entails Γ a τ t cs hs,
    fresh_subst_of_simplifyFresh_entails Γ a τ t cs hs⟩

/-- Pairwise α-equivalence of substituted lists is entailment of the zipped constraints. -/
lemma alphaEquivList_subst_iff_zip_entails (Γ : Context 𝔸 X) (σ : Subst F X 𝔸)
    {ss ts : List (ntm F X 𝔸)} (hlen : ss.length = ts.length) :
    alphaEquivList Γ (ss.map (·.subst σ)) (ts.map (·.subst σ)) = true ↔
      Problem.Entails Γ
        ((ss.zip ts).map (fun p => Constraint.alpha (p.1.subst σ) (p.2.subst σ))) :=
  ⟨alphaEquivList_imp_zip_entails ss ts hlen, alphaEquivList_of_zip_subst_entails Γ σ ss ts hlen⟩

end Nominal
