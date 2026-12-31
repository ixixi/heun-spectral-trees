module

public import HeunSpectralTrees.Periods.IntegralBranch
public import HeunSpectralTrees.Periods.TwoRay

/-! # A finite local envelope of transported relative periods -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ δ : ℝ → ℂ}

theorem integral_variation (hk : 2 ≤ k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ht : Q.eval t ≠ 0) :
    ∃ F : {γ // IsShortestRay k Q t γ} → ℂ → ℂ,
      (∀ γ, IntegralBranch k Q t γ.val (-(F γ))) ∧
      (∀ γ, AnalyticAt ℂ (F γ) t) ∧
      (∀ γ, (F γ t).re = metricHeight k Q t) ∧
      (∀ γ, HasDerivAt (F γ) ((k:ℂ)⁻¹*rayMoment γ.val t) t) ∧
      (∀ᶠ s in 𝓝 t, IsGreatest (range fun γ => (F γ s).re) (metricHeight k Q s)) ∧
      (∀ γ, exp (F γ t) = terminalCoefficient γ.val) ∧
      (∀ᶠ s in 𝓝 t, IsTie k Q s ↔ ∃ i j, i ≠ j ∧
        (F i s).re = metricHeight k Q s ∧ (F j s).re = metricHeight k Q s) := by
  have hk' : 0 < k := by omega
  obtain ⟨ξ,hξ⟩ := exists_root_labels hd
  have he := rootPolynomial_of_monic hQ hξ
  subst Q
  let p : Marked k := (ξ,t)
  have : Finite {γ // RayAt p γ} := (shortestRay_count hk' (natDegree_rootPolynomial p.1)
    (monic_rootPolynomial p.1) hm ht).2.1
  obtain ⟨P,h₀,hp,h⟩ := selected_action_germs (p := p) hk' hm ht
  have hv := eventually_all.mpr fun γ : {γ // RayAt p γ} ↦
    action_variation γ.property hk' hm ht h₀ hp
  have hu := eventually_all.mpr fun γ : {γ // RayAt p γ} ↦
    integral_branch γ.property hk hm ht h₀ hp
  obtain ⟨s,hs,hs',hs₁,hs₀⟩ := (h.and (hv.and (hu.and (eventually_gt_atTop (0:ℝ))))).exists
  choose F g hh using fun γ : {γ // RayAt p γ} ↦ hs γ.val γ.property
  have ha' := fun γ => (hh γ).1
  have hF := fun i => (ha' i).1
  have hg := action_envelope hk' hm ht hF
  let l : ℂ → Marked k := fun w => (ξ,w)
  have hl : HasDerivAt l ((0,1) : Marked k) t :=
    (hasDerivAt_const t ξ).prodMk (hasDerivAt_id' t)
  have ha : AnalyticAt ℂ l t := analyticAt_const.prod analyticAt_id
  refine ⟨fun γ => F γ ∘ l,fun γ => hs₁ γ _ _ (ha' γ) (hh γ).2,
    fun γ => (hF γ).1.comp (f := l) ha,
    fun γ => (hF γ).2.2.1.self_of_nhds γ.property,?_,ha.continuousAt.eventually hg,
    fun γ => (ha' γ).2.2.2.2.2.2.self_of_nhds γ.val γ.property (ha' γ).2.2.1.symm,
    ha.continuousAt.eventually (selected_tie hk' hm ht hs₀ ha')⟩
  intro γ
  have h := (hF γ).1.differentiableAt.hasFDerivAt.comp_hasDerivAt t hl
  rw [hs' γ _ (hF γ)] at h
  simpa only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,sub_zero,one_mul] using h

theorem two_integral_branches (hk : 2 ≤ k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (h : PairAt k Q t γ δ) :
    ∃ A B : ℂ → ℂ, TwoBranches k Q t γ δ A B ∧
      IntegralBranch k Q t γ A ∧ IntegralBranch k Q t δ B := by
  obtain ⟨F,hh,ha,h₀,hv,hg,hx,hi⟩ := integral_variation hk hd hQ hm h.regular
  let Y := {η // IsShortestRay k Q t η}
  let i : Y := ⟨γ,h.first⟩
  let j : Y := ⟨δ,h.second⟩
  have hn : i ≠ j := fun e => h.distinct (congrArg (fun l : Y => rayMoment l.val t) e)
  have ho (l : Y) : l = i ∨ l = j := (h.exhaust l.val l.property).imp Subtype.ext Subtype.ext
  refine ⟨-F i,-F j,⟨(ha i).neg,(ha j).neg,?_,?_,(hv i).neg,(hv j).neg,?_,?_,?_,?_⟩,hh i,hh j⟩
  · simpa only [Pi.neg_apply,neg_neg] using hx i
  · simpa only [Pi.neg_apply,neg_neg] using hx j
  · simp only [Pi.neg_apply,neg_re,h₀]
  · rw [(hv i).neg.deriv,(hv j).neg.deriv,ne_eq,neg_inj]
    exact fun e => h.distinct (mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr (show k ≠ 0 by omega))) e)
  · filter_upwards [hg] with s hs
    simp only [Pi.neg_apply,neg_re,neg_neg]
    apply le_antisymm _ (max_le (hs.2 (mem_range_self i)) (hs.2 (mem_range_self j)))
    obtain ⟨l,hl⟩ := hs.1
    rw [← hl]
    rcases ho l with h'|h' <;> rw [h']
    · exact le_max_left _ _
    · exact le_max_right _ _
  · filter_upwards [hi,hg] with s hs hg'
    rw [hs,Pi.neg_apply,Pi.neg_apply,neg_re,neg_re,neg_inj]
    constructor
    · rintro ⟨a,b,hn',h₁,h₂⟩
      rcases ho a with a₁|a₁ <;> rcases ho b with b₁|b₁ <;> subst a b
      · exact False.elim (hn' rfl)
      · exact h₁.trans h₂.symm
      · exact h₂.trans h₁.symm
      · exact False.elim (hn' rfl)
    · intro he
      obtain ⟨l,hl⟩ := hg'.1
      refine ⟨i,j,hn,?_⟩
      rcases ho l with h'|h' <;> rw [h'] at hl
      · exact ⟨hl,he.symm.trans hl⟩
      · exact ⟨he.trans hl,hl⟩

end HeunSpectralTrees.Periods
