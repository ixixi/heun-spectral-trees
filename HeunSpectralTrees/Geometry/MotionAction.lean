module

public import HeunSpectralTrees.Geometry.LocalAction
public import HeunSpectralTrees.Geometry.MotionAll

/-! # The action computed from the endpoint of a specified continued curve -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Metric Filter
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ : ℝ → ℂ} {s R r ρ : ℝ}
    {P G : Marked k × ℂ → ℂ}

theorem MotionSample.selected_action (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hr : 0 < r) (hR : 0 < R) (hs : R < s)
    (hP : AnalyticAt ℂ P (p,(γ s)⁻¹))
    (he : ∀ᶠ q in 𝓝 p, EndPatch k (rootPolynomial q.1) q.2
        (fun z => P (q,z)) (fun z => G (q,z)) r ρ)
    (ho : ∀ᶠ q in 𝓝 p, ∀ δ, RayAt q δ →
      ∀ x > R, δ x ≠ 0 ∧ (δ x)⁻¹ ∈ ball (0:ℂ) r)
    {g : Marked k → ℂ} (ha : MotionSample p γ s g) :
    ∃ F, SelectedAction p γ P s F g ∧
        ∀ᶠ q in 𝓝 p, Complex.exp (F q + (s:ℂ)) =
          (endMap (fun z => P (q,z)) (g q)⁻¹)⁻¹ := by
  obtain ⟨hg,h₀,hh,hcost,hnear⟩ := ha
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
  refine ⟨F,⟨⟨(hl.comp hW).neg.sub analyticAt_const,?_,?_,g,L,hh,hL,rfl⟩,hg,h₀,hh,hnear,?_,?_⟩,?_⟩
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
  · filter_upwards [hW.continuousAt.eventually hlog] with q hq
    rw [show F q = -L (W q) - (s:ℂ) from rfl,sub_add_cancel,Complex.exp_neg,hq.2]

end HeunSpectralTrees.Geometry
