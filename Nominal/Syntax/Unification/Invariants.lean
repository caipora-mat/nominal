import Nominal.Syntax.Unification.Algorithm

/-!
# Invariants of one step of `unify`

Facts about a single `unifStep` used by the soundness and completeness proofs: the
substitution only grows, it stays disjoint from the metavariables of the remaining problem, and
it stays idempotent.
-/

namespace Nominal

open Core

variable {F X 𝔸 : Type*} [DecidableEq F] [DecidableEq X] [Name 𝔸]

/-! ### `σ` only grows -/

/-- `unifStep` extends σ, at the level of the *action* on terms: there is an `ε`
    with `t.subst σ_next = (t.subst σ).subst ε` for every `t`.  For
    non-instantiation cases `ε = []`; for the instantiation cases `σ_next` is
    `σ.comp [binding]` and `ε = [binding]` (via `subst_comp`).  (Under
    simultaneous substitution `σ_next` is not literally `σ ++ ε`, but it acts as
    the composition, which is what the soundness proof consumes.) -/
lemma unifStep_σ_extends (c : UnifConstraint F X 𝔸) (rest : UnifProblem F X 𝔸)
    (σ : Subst F X 𝔸) (Pr' : UnifProblem F X 𝔸) (σ_next : Subst F X 𝔸)
    (h : unifStep c rest σ = .next Pr' σ_next) :
    ∃ ε, ∀ t : ntm F X 𝔸, t.subst σ_next = (t.subst σ).subst ε := by
  cases UnifRule.of_unifStep h with
  | instL π x u _ | instR π x u _ =>
    exact ⟨[(x, u.permute π.reverse)], fun t => ntm.subst_comp t σ _⟩
  | _ => exact ⟨[], fun t => (ntm.subst_nil _).symm⟩

/-- `unify` extends σ at the level of the action: `t.subst σ' = (t.subst σ).subst τ`
    for some `τ` and every `t`.  (Action-level form of "σ' extends σ", the
    composition being `Subst.comp`.) -/
lemma unify_σ_prefix : ∀ (Pr : UnifProblem F X 𝔸) (σ : Subst F X 𝔸) (ds : List (𝔸 × X)),
    ∀ (ds' : List (𝔸 × X)) (σ' : Subst F X 𝔸),
      unify Pr σ ds = some (ds', σ') →
      ∃ τ, ∀ t : ntm F X 𝔸, t.subst σ' = (t.subst σ).subst τ := by
  intro Pr σ ds
  induction Pr, σ, ds using unify.induct with
  | case1 σ ds =>
    intro ds' σ' h
    simp only [unify, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨[], fun t => by rw [h.2, ntm.subst_nil]⟩
  | case2 σ ds c rest hfail =>
    intro ds' σ' h
    rw [unify, hfail] at h; cases h
  | case3 σ ds c rest a x hctx ih =>
    intro ds' σ' h
    rw [unify, hctx] at h
    exact ih ds' σ' h
  | case4 σ ds c rest Pr' σ_next hnext ih =>
    intro ds' σ' h
    rw [unify, hnext] at h
    obtain ⟨ε1, hε1⟩ := unifStep_σ_extends c rest σ Pr' σ_next hnext
    obtain ⟨ε2, hε2⟩ := ih ds' σ' h
    exact ⟨ε1.comp ε2, fun t => by rw [hε2 t, hε1 t, ntm.subst_comp]⟩

/-! ### Metavariables and the disjointness invariant -/

/-- Metavariables of a single unification constraint. -/
def UnifConstraint.metavars : UnifConstraint F X 𝔸 → Finset X
  | .fresh _ t => t.metavars
  | .unif s t  => s.metavars ∪ t.metavars

/-- All metavariables appearing in a problem (both `.unif` and `.fresh` sides). -/
def UnifProblem.allMetavars : UnifProblem F X 𝔸 → Finset X
  | [] => ∅
  | c :: rest => c.metavars ∪ UnifProblem.allMetavars rest

@[simp] lemma UnifProblem.allMetavars_nil :
    UnifProblem.allMetavars ([] : UnifProblem F X 𝔸) = ∅ := rfl

@[simp] lemma UnifProblem.allMetavars_cons (c : UnifConstraint F X 𝔸)
    (rest : UnifProblem F X 𝔸) :
    UnifProblem.allMetavars (c :: rest) = c.metavars ∪ UnifProblem.allMetavars rest := rfl

@[simp] lemma UnifProblem.allMetavars_append (Pr Pr' : UnifProblem F X 𝔸) :
    UnifProblem.allMetavars (Pr ++ Pr') =
      UnifProblem.allMetavars Pr ∪ UnifProblem.allMetavars Pr' := by
  induction Pr with
  | nil => simp
  | cons c rest ih =>
    simp [UnifProblem.allMetavars_cons, ih, Finset.union_assoc]

/-- `σ` is disjoint from `Pr`'s metavariables. -/
def Subst.disjointPr (σ : Subst F X 𝔸) (Pr : UnifProblem F X 𝔸) : Prop :=
  ∀ x ∈ UnifProblem.allMetavars Pr, x ∉ Subst.dom σ

lemma Subst.disjointPr_cons {σ : Subst F X 𝔸} {c : UnifConstraint F X 𝔸}
    {rest : UnifProblem F X 𝔸} (h : σ.disjointPr (c :: rest)) :
    σ.disjointPr rest := by
  intro x hx; exact h x (by simp [hx])

lemma Subst.disjointPr_cons_head {σ : Subst F X 𝔸} {c : UnifConstraint F X 𝔸}
    {rest : UnifProblem F X 𝔸} (h : σ.disjointPr (c :: rest)) :
    ∀ x ∈ c.metavars, x ∉ Subst.dom σ := by
  intro x hx; exact h x (by simp [hx])

lemma Subst.disjointPr_append {σ : Subst F X 𝔸} {Pr Pr' : UnifProblem F X 𝔸}
    (h : σ.disjointPr (Pr ++ Pr')) :
    σ.disjointPr Pr ∧ σ.disjointPr Pr' := by
  refine ⟨?_, ?_⟩ <;> intro x hx <;> exact h x (by simp [hx])

lemma Subst.disjointPr_append_of {σ : Subst F X 𝔸} {Pr Pr' : UnifProblem F X 𝔸}
    (h1 : σ.disjointPr Pr) (h2 : σ.disjointPr Pr') :
    σ.disjointPr (Pr ++ Pr') := by
  intro x hx
  simp only [UnifProblem.allMetavars_append, Finset.mem_union] at hx
  rcases hx with hx | hx
  · exact h1 x hx
  · exact h2 x hx

lemma Subst.disjointPr_subset {σ : Subst F X 𝔸} {Pr Pr' : UnifProblem F X 𝔸}
    (h : UnifProblem.allMetavars Pr' ⊆ UnifProblem.allMetavars Pr)
    (hdisj : σ.disjointPr Pr) : σ.disjointPr Pr' :=
  fun x hx => hdisj x (h hx)

/-- Disjoint extends to `σ ++ [(x, u)]` if the added binding doesn't introduce
    new dom-conflict with Pr's metavars (x ∉ allMetavars Pr). -/
lemma Subst.disjointPr_append_singleton {σ : Subst F X 𝔸} {Pr : UnifProblem F X 𝔸}
    {x : X} {u : ntm F X 𝔸}
    (hdisj : σ.disjointPr Pr) (hx : x ∉ UnifProblem.allMetavars Pr) :
    (σ ++ [(x, u)]).disjointPr Pr := by
  intro y hy
  have hy_dom : y ∉ Subst.dom σ := hdisj y hy
  rw [Subst.dom_append, Subst.dom_singleton]
  intro hmem
  rcases Finset.mem_union.mp hmem with h | h
  · exact hy_dom h
  · rw [Finset.mem_singleton] at h
    subst h
    exact hx hy

mutual
  lemma simplifyFresh_metavars_subset (a : 𝔸) :
      ∀ (t : ntm F X 𝔸) (cs : Problem F X 𝔸),
        simplifyFresh a t = some cs →
        ∀ c ∈ cs, ∀ x ∈ c.toUnif.metavars, x ∈ t.metavars
    | .atm b, cs, h, c, hc => by
      simp only [simplifyFresh] at h
      by_cases hab : a = b
      · rw [if_pos hab] at h; cases h
      · rw [if_neg hab] at h
        injection h with heq; subst heq
        nomatch hc
    | .mvar π y, cs, h, c, hc => by
      simp only [simplifyFresh] at h
      injection h with heq; subst heq
      rw [List.mem_singleton] at hc
      subst hc
      intro x hx
      simp [Constraint.toUnif, UnifConstraint.metavars, ntm.metavars] at hx
      simp [ntm.metavars, hx]
    | .fapp _ ts, cs, h, c, hc => by
      simp only [simplifyFresh] at h
      exact simplifyFreshList_metavars_subset a ts cs h c hc
    | .abs b t', cs, h, c, hc => by
      simp only [simplifyFresh] at h
      by_cases hab : a = b
      · rw [if_pos hab] at h
        injection h with heq; subst heq
        nomatch hc
      · rw [if_neg hab] at h
        intro x hx
        have := simplifyFresh_metavars_subset a t' cs h c hc x hx
        simp [ntm.metavars]; exact this

  lemma simplifyFreshList_metavars_subset (a : 𝔸) :
      ∀ (ts : List (ntm F X 𝔸)) (cs : Problem F X 𝔸),
        simplifyFreshList a ts = some cs →
        ∀ c ∈ cs, ∀ x ∈ c.toUnif.metavars, x ∈ ntmList.metavars ts
    | [], cs, h, c, hc => by
      simp only [simplifyFreshList] at h
      injection h with heq; subst heq; nomatch hc
    | t :: ts', cs, h, c, hc => by
      simp only [simplifyFreshList] at h
      cases hf : simplifyFresh a t with
      | none => rw [hf] at h; cases h
      | some cs₁ =>
        cases hg : simplifyFreshList a ts' with
        | none => rw [hf, hg] at h; cases h
        | some cs₂ =>
          rw [hf, hg] at h
          injection h with heq; subst heq
          rcases List.mem_append.mp hc with hc | hc
          · intro x hx
            have := simplifyFresh_metavars_subset a t cs₁ hf c hc x hx
            simp [ntmList.metavars]; left; exact this
          · intro x hx
            have := simplifyFreshList_metavars_subset a ts' cs₂ hg c hc x hx
            simp [ntmList.metavars]; right; exact this
end

/-- Subset bound: metavars of a mapped-toUnif problem are bounded by the
    aggregated bound of each leaf. -/
lemma allMetavars_map_toUnif_subset (cs : Problem F X 𝔸) (target : Finset X)
    (h : ∀ c ∈ cs, ∀ x ∈ c.toUnif.metavars, x ∈ target) :
    UnifProblem.allMetavars (cs.map (·.toUnif)) ⊆ target := by
  induction cs with
  | nil => simp
  | cons c cs' ih =>
    intro x hx
    simp only [List.map_cons, UnifProblem.allMetavars_cons, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact h c List.mem_cons_self x hx
    · exact ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')) hx

mutual
  lemma ntm.applyOne_metavars_subset (t : ntm F X 𝔸) (x : X) (u : ntm F X 𝔸) :
      (t.applyOne x u).metavars ⊆ (t.metavars \ {x}) ∪ u.metavars := by
    match t with
    | .atm _ => simp [ntm.applyOne, ntm.metavars]
    | .mvar π y =>
      simp only [ntm.applyOne]
      by_cases hy : y = x
      · rw [if_pos hy, ntm.permute_metavars]
        intro z hz; simp [Finset.mem_union]; right; exact hz
      · rw [if_neg hy]
        intro z hz
        simp only [ntm.metavars, Finset.mem_singleton] at hz
        subst hz
        simp [ntm.metavars, hy]
    | .fapp f ts =>
      simp only [ntm.applyOne, ntm.metavars]
      exact ntmList.applyOne_metavars_subset ts x u
    | .abs b t' =>
      simp only [ntm.applyOne, ntm.metavars]
      exact ntm.applyOne_metavars_subset t' x u

  lemma ntmList.applyOne_metavars_subset (ts : List (ntm F X 𝔸)) (x : X)
      (u : ntm F X 𝔸) :
      ntmList.metavars (ts.map (·.applyOne x u)) ⊆
        (ntmList.metavars ts \ {x}) ∪ u.metavars := by
    match ts with
    | [] => simp [ntmList.metavars]
    | t :: ts' =>
      simp only [List.map_cons, ntmList.metavars]
      intro z hz
      simp only [Finset.mem_union] at hz
      rcases hz with hz | hz
      · have := ntm.applyOne_metavars_subset t x u hz
        simp only [Finset.mem_union, Finset.mem_sdiff,
                   Finset.mem_singleton] at this ⊢
        rcases this with ⟨hz1, hz2⟩ | hz
        · left; refine ⟨?_, hz2⟩; left; exact hz1
        · right; exact hz
      · have := ntmList.applyOne_metavars_subset ts' x u hz
        simp only [Finset.mem_union, Finset.mem_sdiff,
                   Finset.mem_singleton] at this ⊢
        rcases this with ⟨hz1, hz2⟩ | hz
        · left; refine ⟨?_, hz2⟩; right; exact hz1
        · right; exact hz
end

lemma ntm.subst_singleton_metavars_subset (t : ntm F X 𝔸) (x : X) (u : ntm F X 𝔸) :
    (t.subst [(x, u)]).metavars ⊆ (t.metavars \ {x}) ∪ u.metavars := by
  rw [ntm.subst_singleton]
  exact ntm.applyOne_metavars_subset t x u

lemma UnifConstraint.applySubst_singleton_metavars_subset (c : UnifConstraint F X 𝔸)
    (x : X) (u : ntm F X 𝔸) :
    (c.applySubst [(x, u)]).metavars ⊆ (c.metavars \ {x}) ∪ u.metavars := by
  cases c with
  | fresh a t =>
    simp only [UnifConstraint.applySubst, UnifConstraint.metavars]
    exact ntm.subst_singleton_metavars_subset t x u
  | unif s t =>
    simp only [UnifConstraint.applySubst, UnifConstraint.metavars]
    intro z hz
    simp only [Finset.mem_union] at hz
    rcases hz with hz | hz
    · have := ntm.subst_singleton_metavars_subset s x u hz
      simp only [Finset.mem_union, Finset.mem_sdiff,
                 Finset.mem_singleton] at this ⊢
      rcases this with ⟨h1, h2⟩ | h
      · left; refine ⟨?_, h2⟩; left; exact h1
      · right; exact h
    · have := ntm.subst_singleton_metavars_subset t x u hz
      simp only [Finset.mem_union, Finset.mem_sdiff,
                 Finset.mem_singleton] at this ⊢
      rcases this with ⟨h1, h2⟩ | h
      · left; refine ⟨?_, h2⟩; right; exact h1
      · right; exact h

lemma UnifProblem.applySubst_singleton_metavars_subset (Pr : UnifProblem F X 𝔸)
    (x : X) (u : ntm F X 𝔸) :
    UnifProblem.allMetavars (Pr.applySubst [(x, u)]) ⊆
      (UnifProblem.allMetavars Pr \ {x}) ∪ u.metavars := by
  induction Pr with
  | nil => intro z hz; simp [UnifProblem.applySubst, UnifProblem.allMetavars] at hz
  | cons c rest ih =>
    intro z hz
    simp only [UnifProblem.applySubst, List.map_cons,
               UnifProblem.allMetavars_cons, Finset.mem_union] at hz
    rcases hz with hz | hz
    · have := UnifConstraint.applySubst_singleton_metavars_subset c x u hz
      simp only [Finset.mem_union, Finset.mem_sdiff,
                 UnifProblem.allMetavars_cons, Finset.mem_singleton] at this ⊢
      rcases this with ⟨h1, h2⟩ | h
      · left; refine ⟨?_, h2⟩; left; exact h1
      · right; exact h
    · have := ih hz
      simp only [Finset.mem_union, Finset.mem_sdiff,
                 UnifProblem.allMetavars_cons, Finset.mem_singleton] at this ⊢
      rcases this with ⟨h1, h2⟩ | h
      · left; refine ⟨?_, h2⟩; right; exact h1
      · right; exact h

/-- t.metavars ⊆ ntmList.metavars ts if t ∈ ts. -/
lemma ntmList.mem_metavars_of_mem {t : ntm F X 𝔸} {ts : List (ntm F X 𝔸)}
    (h : t ∈ ts) {z : X} (hz : z ∈ t.metavars) :
    z ∈ ntmList.metavars ts := by
  induction ts with
  | nil => cases h
  | cons t' ts' ih =>
    simp only [ntmList.metavars, Finset.mem_union]
    rcases List.mem_cons.mp h with rfl | h
    · left; exact hz
    · right; exact ih h

/-- General: allMetavars of mapped list bounded by per-element target. -/
lemma allMetavars_map_subset {α : Type*} (l : List α) (f : α → UnifConstraint F X 𝔸)
    (target : Finset X) (h : ∀ a ∈ l, ∀ x ∈ (f a).metavars, x ∈ target) :
    UnifProblem.allMetavars (l.map f) ⊆ target := by
  induction l with
  | nil => simp
  | cons a l' ih =>
    intro x hx
    simp only [List.map_cons, UnifProblem.allMetavars_cons, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact h a List.mem_cons_self x hx
    · exact ih (fun a' ha' => h a' (List.mem_cons_of_mem _ ha')) hx

/-! ### One step preserves idempotence -/

/-- Common pattern for unifStep instantiation: σ_next = σ ++ [(x, u_perm)],
    Pr' = rest.applySubst [(x, u_perm)]. -/
lemma instantiation_invariant
    (σ : Subst F X 𝔸) (rest : UnifProblem F X 𝔸) (c : UnifConstraint F X 𝔸)
    (x : X) (u_perm : ntm F X 𝔸)
    (hσ : σ.IsIdempotent)
    (hdisj : σ.disjointPr (c :: rest))
    (hx_in_c : x ∈ c.metavars)
    (hu_perm_in_c : ∀ z ∈ u_perm.metavars, z ∈ c.metavars)
    (hocc : u_perm.occursIn x = false) :
    (σ.comp [(x, u_perm)]).IsIdempotent ∧
    (σ.comp [(x, u_perm)]).disjointPr (rest.applySubst [(x, u_perm)]) := by
  have hx_dom : x ∉ Subst.dom σ := by
    apply hdisj
    simp [UnifProblem.allMetavars_cons]; left; exact hx_in_c
  have hu_fixed : u_perm.subst σ = u_perm := by
    apply ntm.subst_of_disjoint_dom
    intro y hy
    rw [ntm.occursIn_false_iff_not_mem_metavars]
    intro hy_in
    have hy_c : y ∈ c.metavars := hu_perm_in_c y hy_in
    exact hdisj y (by simp [UnifProblem.allMetavars_cons]; left; exact hy_c) hy
  refine ⟨Subst.IsIdempotent.comp_singleton hσ hu_fixed hocc, ?_⟩
  intro y hy
  have hperm := UnifProblem.applySubst_singleton_metavars_subset rest x u_perm hy
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton] at hperm
  rw [Subst.dom_comp, Subst.dom_singleton]
  intro hmem
  simp only [Finset.mem_union, Finset.mem_singleton] at hmem
  rcases hperm with ⟨hy_rest, hy_ne⟩ | hy_perm
  · rcases hmem with hmem | hmem
    · exact hdisj y (by simp [UnifProblem.allMetavars_cons]; right; exact hy_rest) hmem
    · exact hy_ne hmem
  · rcases hmem with hmem | hmem
    · have hy_c : y ∈ c.metavars := hu_perm_in_c y hy_perm
      exact hdisj y (by simp [UnifProblem.allMetavars_cons]; left; exact hy_c) hmem
    · subst hmem
      rw [ntm.occursIn_false_iff_not_mem_metavars] at hocc
      exact hocc hy_perm

/-- One unifStep preserves σ.IsIdempotent and σ.disjointPr (under invariant). -/
lemma unifStep_next_idempotent_and_disjoint
    (c : UnifConstraint F X 𝔸) (rest : UnifProblem F X 𝔸) (σ : Subst F X 𝔸)
    (Pr' : UnifProblem F X 𝔸) (σ_next : Subst F X 𝔸)
    (h : unifStep c rest σ = .next Pr' σ_next)
    (hσ : σ.IsIdempotent)
    (hdisj : σ.disjointPr (c :: rest)) :
    σ_next.IsIdempotent ∧ σ_next.disjointPr Pr' := by
  cases UnifRule.of_unifStep h with
  | fresh a t cs ht hcs =>
    refine ⟨hσ, ?_⟩
    apply Subst.disjointPr_append_of (Subst.disjointPr_cons hdisj)
    apply Subst.disjointPr_subset
      (allMetavars_map_toUnif_subset cs (UnifProblem.allMetavars
        (UnifConstraint.fresh a t :: rest))
        (fun c' hc' x hx => by
          simp only [UnifProblem.allMetavars_cons, Finset.mem_union]
          left
          exact simplifyFresh_metavars_subset a t cs hcs c' hc' x hx))
    exact hdisj
  | atm a => exact ⟨hσ, Subst.disjointPr_cons hdisj⟩
  | mvarSame π π' x =>
    refine ⟨hσ, ?_⟩
    apply Subst.disjointPr_append_of (Subst.disjointPr_cons hdisj)
    apply Subst.disjointPr_subset
      (allMetavars_map_subset (dsList π π')
        (fun a => UnifConstraint.fresh a (ntm.mvar [] x))
        (UnifProblem.allMetavars
          (UnifConstraint.unif (ntm.mvar π x) (ntm.mvar (X := X) π' x) :: rest))
        (fun a _ z hz => by
          simp only [UnifConstraint.metavars, ntm.metavars,
                     Finset.mem_singleton] at hz
          subst hz
          simp [UnifProblem.allMetavars_cons, UnifConstraint.metavars,
                ntm.metavars]))
    exact hdisj
  | instL π x u hocc =>
    refine instantiation_invariant σ rest _ x (u.permute π.reverse) hσ hdisj ?_ ?_ ?_
    · simp [UnifConstraint.metavars, ntm.metavars]
    · intro z hz
      rw [ntm.permute_metavars] at hz
      simp [UnifConstraint.metavars, hz]
    · rw [ntm.occursIn_permute]; exact hocc
  | instR π x u hocc =>
    refine instantiation_invariant σ rest _ x (u.permute π.reverse) hσ hdisj ?_ ?_ ?_
    · simp [UnifConstraint.metavars, ntm.metavars]
    · intro z hz
      rw [ntm.permute_metavars] at hz
      simp [UnifConstraint.metavars, hz]
    · rw [ntm.occursIn_permute]; exact hocc
  | fapp f ss ts hlen =>
    refine ⟨hσ, ?_⟩
    apply Subst.disjointPr_append_of
    · apply Subst.disjointPr_subset
        (allMetavars_map_subset (ss.zip ts)
          (fun p => UnifConstraint.unif p.1 p.2)
          (UnifProblem.allMetavars
            (UnifConstraint.unif (ntm.fapp (X := X) (𝔸 := 𝔸) f ss)
                                 (ntm.fapp (X := X) (𝔸 := 𝔸) f ts) :: rest))
          (fun p hp z hz => by
            obtain ⟨hp1, hp2⟩ := List.of_mem_zip hp
            simp only [UnifConstraint.metavars, Finset.mem_union] at hz
            simp only [UnifProblem.allMetavars_cons, UnifConstraint.metavars,
                       ntm.metavars, Finset.mem_union]
            left
            rcases hz with hz | hz
            · left; exact ntmList.mem_metavars_of_mem hp1 hz
            · right; exact ntmList.mem_metavars_of_mem hp2 hz))
      exact hdisj
    · exact Subst.disjointPr_cons hdisj
  | absSame a s t =>
    refine ⟨hσ, ?_⟩
    intro y hy
    exact hdisj y (by
      simp only [UnifProblem.allMetavars_cons, UnifConstraint.metavars,
                 ntm.metavars] at hy ⊢
      exact hy)
  | absDiff a b s t hab =>
    refine ⟨hσ, ?_⟩
    intro y hy
    exact hdisj y (by
      simp only [UnifProblem.allMetavars_cons, UnifConstraint.metavars,
                 ntm.metavars, ntm.permute_metavars,
                 Finset.mem_union] at hy ⊢
      tauto)

/-! ### Which constraints defer a freshness obligation -/

/-- Inversion of `.ctx`: only `.fresh _ (.mvar _ _)` produces it. -/
lemma unifStep_ctx_inv (c : UnifConstraint F X 𝔸) (rest : UnifProblem F X 𝔸)
    (σ : Subst F X 𝔸) (a : 𝔸) (x : X) (h : unifStep c rest σ = .ctx a x) :
    ∃ (b : 𝔸) (π : LPerm 𝔸), c = .fresh b (.mvar π x) ∧ a = LPermApply π.reverse b := by
  cases c with
  | fresh b t =>
    cases t with
    | mvar π y =>
      simp only [unifStep, StepResult.ctx.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨b, π, rfl, rfl⟩
    | atm a' =>
      simp only [unifStep] at h
      cases hcs : simplifyFresh b (.atm (F := F) (X := X) a') with
      | none => rw [hcs] at h; cases h
      | some cs => rw [hcs] at h; cases h
    | fapp f ts =>
      simp only [unifStep] at h
      cases hcs : simplifyFresh b (.fapp f ts) with
      | none => rw [hcs] at h; cases h
      | some cs => rw [hcs] at h; cases h
    | abs c t =>
      simp only [unifStep] at h
      cases hcs : simplifyFresh b (.abs c t) with
      | none => rw [hcs] at h; cases h
      | some cs => rw [hcs] at h; cases h
  | unif s t =>
    cases s <;> cases t <;>
      first
        | (simp only [unifStep] at h; split_ifs at h)
        | (simp only [unifStep] at h; cases h)

end Nominal
