module

public import HeunSpectralTrees.Geometry.AnalyticSample
public import HeunSpectralTrees.Geometry.Winner

/-! # A holomorphic action continued from each base ray -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Metric Filter
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ : ℝ → ℂ} {s R r ρ : ℝ}
    {P G : Marked k × ℂ → ℂ}

def ActionAt (p : Marked k) (γ : ℝ → ℂ) (P : Marked k × ℂ → ℂ)
    (s : ℝ) (F : Marked k → ℂ) : Prop :=
  AnalyticAt ℂ F p ∧
  (∀ᶠ q in 𝓝 p, (F q).re ≤ metricHeight k (rootPolynomial q.1) q.2) ∧
  (∀ᶠ q in 𝓝 (p,γ), RayAt q.1 q.2 →
    (F q.1).re = metricHeight k (rootPolynomial q.1.1) q.1.2) ∧
  ∃ (g : Marked k → ℂ) (L : ℂ → ℂ), SampleHistory p γ s g ∧
    HasDerivAt L (endMap (fun z => P (p,z)) (g p)⁻¹)⁻¹
      (endMap (fun z => P (p,z)) (g p)⁻¹) ∧
    F = (fun q : Marked k => -L (endMap (fun z => P (q,z)) (g q)⁻¹) - (s:ℂ))

def SelectedAction (p : Marked k) (γ : ℝ → ℂ) (P : Marked k × ℂ → ℂ)
    (s : ℝ) (F : Marked k → ℂ) (g : Marked k → ℂ) : Prop :=
  ActionAt p γ P s F ∧ AnalyticAt ℂ g p ∧ g p = γ s ∧ SampleHistory p γ s g ∧
  (∀ᶠ q in 𝓝 (p,γ), RayAt q.1 q.2 → q.2 s = g q.1) ∧
  (∀ᶠ q in 𝓝 p, (F q).re = metricHeight k (rootPolynomial q.1) q.2 ↔
    ∃ δ, RayAt q δ ∧ δ s = g q) ∧
  ∀ᶠ q in 𝓝 p, ∀ δ, RayAt q δ → δ s = g q → Complex.exp (F q) = terminalCoefficient δ

theorem selected_action_from_sample (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hr : 0 < r) (hR : 0 < R) (hs : R < s)
    (hP : AnalyticAt ℂ P (p,(γ s)⁻¹))
    (he : ∀ᶠ q in 𝓝 p, EndPatch k (rootPolynomial q.1) q.2
        (fun z => P (q,z)) (fun z => G (q,z)) r ρ)
    (ho : ∀ᶠ q in 𝓝 p, ∀ δ, RayAt q δ →
      ∀ x > R, δ x ≠ 0 ∧ (δ x)⁻¹ ∈ ball (0:ℂ) r)
    (ha : AnalyticSample p γ s) :
    ∃ F g, SelectedAction p γ P s F g := by
  obtain ⟨g,hg,h₀,hh,hcost,hnear⟩ := ha
  let W := fun q => endMap (fun z => P (q,z)) (g q)⁻¹
  obtain ⟨hz,hb⟩ := ho.self_of_nhds γ hγ s hs
  rw [← h₀] at hz hb hP
  have hi := hg.inv hz
  have hW : AnalyticAt ℂ W p := hi.mul
    (hP.comp (f := fun q => (q,(g q)⁻¹)) (analyticAt_id.prod hi)).cexp'
  obtain ⟨L,hl,hL,hlog⟩ := logarithm_at
    (show W p ≠ 0 from mul_ne_zero (inv_ne_zero hz) (Complex.exp_ne_zero _))
  let F := fun q => -L (W q) - (s:ℂ)
  have hm' := (continuous_fst.tendsto p).eventually (eventually_multiplicity_lt hm)
  have hv : ∀ᶠ q in 𝓝 p, (F q).re = -Real.log ‖W q‖ - s := by
    filter_upwards [hW.continuousAt.eventually hlog] with q hq
    simp only [F,Complex.sub_re,Complex.neg_re,Complex.ofReal_re,hq.1]
  refine ⟨F,g,⟨(hl.comp hW).neg.sub analyticAt_const,?_,?_,g,L,hh,hL,rfl⟩,hg,h₀,hh,hnear,?_,?_⟩
  · filter_upwards [hv,he,hm',hcost,hg.continuousAt.eventually_ne hz,
      hi.continuousAt.eventually (isOpen_ball.mem_nhds hb)] with q hq he' hm'' hc hn hb'
    rw [hq]
    exact he'.compare hr hk (natDegree_rootPolynomial q.1) (monic_rootPolynomial _) hm'' hn hb' hc
  · have ht := continuous_fst.tendsto (p,γ)
    filter_upwards [ht.eventually hv,ht.eventually he,ht.eventually hm',ht.eventually ho,hnear]
      with q hq he' hm'' ho' h' hδ
    rw [hq]
    unfold W
    rw [← h' hδ]
    exact he'.ray_value hr hk (natDegree_rootPolynomial q.1.1) (monic_rootPolynomial _) hm''
      hδ hR (ho' _ hδ) hs
  · filter_upwards [hv,he,hm',hcost,hg.continuousAt.eventually_ne hz,
      hi.continuousAt.eventually (isOpen_ball.mem_nhds hb),ho] with q hq he' hm'' hc hn hb' ho'
    rw [hq]
    exact he'.exactly_when_minimal hr hk (natDegree_rootPolynomial q.1)
      (monic_rootPolynomial q.1) hm'' hR ho' hs hn hb' hc
  · filter_upwards [hW.continuousAt.eventually hlog,he,hm',ho] with q hq he' hm'' ho' δ hδ hδ'
    have ht := he'.ray_terminal hr hk (natDegree_rootPolynomial q.1)
      (monic_rootPolynomial _) hm'' hδ hR (ho' δ hδ) hs
    rw [hδ'] at ht
    change (Real.exp s:ℂ) * W q = (terminalCoefficient δ)⁻¹ at ht
    apply inv_injective
    rw [← ht]
    unfold F
    rw [← Complex.exp_neg,neg_sub,sub_neg_eq_add,Complex.exp_add,hq.2,Complex.ofReal_exp]

theorem action_from_sample (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hr : 0 < r) (hR : 0 < R) (hs : R < s)
    (hP : AnalyticAt ℂ P (p,(γ s)⁻¹))
    (he : ∀ᶠ q in 𝓝 p, EndPatch k (rootPolynomial q.1) q.2
        (fun z => P (q,z)) (fun z => G (q,z)) r ρ)
    (ho : ∀ᶠ q in 𝓝 p, ∀ δ, RayAt q δ →
      ∀ x > R, δ x ≠ 0 ∧ (δ x)⁻¹ ∈ ball (0:ℂ) r)
    (ha : AnalyticSample p γ s) :
    ∃ F, ActionAt p γ P s F := by
  obtain ⟨F,_,h⟩ := selected_action_from_sample hγ hk hm hr hR hs hP he ho ha
  exact ⟨F,h.1⟩

theorem selected_actions (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hq : (rootPolynomial p.1).eval p.2 ≠ 0) :
    ∃ P : Marked k × ℂ → ℂ, (∀ q, P (q,0) = 0) ∧
      (∀ᶠ q in 𝓝 (p,(0:ℂ)), AnalyticAt ℂ P q ∧
        HasDerivAt (fun z => P (q.1,z))
          (dslope (endFactor k (rootPolynomial q.1.1) q.1.2) 0 q.2) q.2) ∧
      ∀ᶠ s in atTop, ∀ γ, RayAt p γ → ∃ F g, SelectedAction p γ P s F g := by
  obtain ⟨P,G,r,ρ,hr,_,h₀,hP,he⟩ := end_patch p
  obtain ⟨r₀,hr₀,hP'⟩ := product_radius hP
  obtain ⟨R,hR,ho⟩ := uniform_escape hk hm (lt_min hr hr₀)
  refine ⟨P,h₀,hP,?_⟩
  filter_upwards [eventually_gt_atTop R] with s hs γ hγ
  have hb := (ho.self_of_nhds γ hγ s hs).2
  have hp := (hP'.self_of_nhds _ (ball_subset_ball (min_le_right _ _) hb)).1
  refine selected_action_from_sample hγ hk hm hr hR hs hp he ?_
    (analytic_sample hγ hk hm hq (hR.trans hs))
  filter_upwards [ho] with q hh δ hδ x hx
  exact ⟨(hh δ hδ x hx).1,ball_subset_ball (min_le_left _ _) (hh δ hδ x hx).2⟩

theorem analytic_actions (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hq : (rootPolynomial p.1).eval p.2 ≠ 0) :
    ∃ P : Marked k × ℂ → ℂ, (∀ q, P (q,0) = 0) ∧
      (∀ᶠ q in 𝓝 (p,(0:ℂ)), AnalyticAt ℂ P q ∧
        HasDerivAt (fun z => P (q.1,z))
          (dslope (endFactor k (rootPolynomial q.1.1) q.1.2) 0 q.2) q.2) ∧
      ∀ᶠ s in atTop, ∀ γ, RayAt p γ → ∃ F, ActionAt p γ P s F := by
  obtain ⟨P,h₀,hP,h⟩ := selected_actions hk hm hq
  refine ⟨P,h₀,hP,?_⟩
  filter_upwards [h] with s hs γ hγ
  obtain ⟨F,_,hf⟩ := hs γ hγ
  exact ⟨F,hf.1⟩

end HeunSpectralTrees.Geometry
