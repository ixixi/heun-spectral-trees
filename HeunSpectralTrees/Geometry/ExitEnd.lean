module

public import HeunSpectralTrees.Geometry.ExitBase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Terminal logarithms at regular points near infinity -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ : ℝ → ℂ} {s x y r : ℝ} {U : Marked k × ℂ → ℂ}


def ExitGerm (p : Marked k) (γ : ℝ → ℂ) (s : ℝ) (U : Marked k × ℂ → ℂ) : Prop :=
  (∀ᶠ q in 𝓝 (p,γ s), AnalyticAt ℂ U q ∧
    fiberRate U q ^ k = (q.2 - q.1.2) / (rootPolynomial q.1.1).eval q.2) ∧
  fiberRate U (p,γ s) * deriv γ s = 1 ∧
  ∀ᶠ q in 𝓝 (p,γ), RayAt q.1 q.2 →
    Complex.exp (U (q.1,q.2 s) - (s:ℂ)) = terminalCoefficient q.2

theorem end_log_deriv {Q : Polynomial ℂ} {P L : ℂ → ℂ} {z t : ℂ}
    (hQ : Q.Monic) (hz : z ≠ 0)
    (hp : HasDerivAt P (dslope (endFactor k Q t) 0 z⁻¹) z⁻¹)
    (hl : AnalyticAt ℂ L (endMap P z⁻¹))
    (he : ∀ᶠ w in 𝓝 (endMap P z⁻¹), Complex.exp (L w) = w) :
    HasDerivAt (fun a => -L (endMap P a⁻¹)) (endDifferential k Q t z) z := by
  have h₁ := hl.differentiableAt.hasDerivAt
  have hh := h₁.cexp.unique ((hasDerivAt_id' _).congr_of_eventuallyEq he)
  rw [he.self_of_nhds] at hh
  have h₂ := (endMap_deriv hQ hp).comp (h := fun a : ℂ => a⁻¹) z ((hasDerivAt_id' z).inv hz)
  have h₃ := (h₁.comp z h₂).neg
  convert! h₃ using 1
  unfold endDifferential
  unfold endMap at hh
  calc
    _ = z⁻¹ * Complex.exp (P z⁻¹) * deriv L (endMap P z⁻¹) *
        (endFactor k Q t z⁻¹ / z) := by rw [show z⁻¹ * Complex.exp (P z⁻¹) *
          deriv L (endMap P z⁻¹) = 1 from hh, one_mul]
    _ = _ := by ring

theorem exit_end (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k) :
    ∀ᶠ s in atTop, ∃ U, ExitGerm p γ s U := by
  obtain ⟨P,G,r,ρ,hr,_,_,hP,he⟩ := end_patch p
  obtain ⟨r₀,hr₀,hP'⟩ := product_radius hP
  obtain ⟨R,hR,ho'⟩ := uniform_escape hk hm (lt_min hr hr₀)
  have ho : ∀ᶠ q in 𝓝 p, ∀ δ, RayAt q δ → ∀ x > R,
      δ x ≠ 0 ∧ (δ x)⁻¹ ∈ ball (0:ℂ) r := by
    filter_upwards [ho'] with q hh δ hδ x hx
    exact ⟨(hh δ hδ x hx).1,ball_subset_ball (min_le_left _ _) (hh δ hδ x hx).2⟩
  filter_upwards [eventually_gt_atTop R] with s hs
  obtain ⟨hz,hb⟩ := ho'.self_of_nhds γ hγ s hs
  have hp := (hP'.self_of_nhds _ (ball_subset_ball (min_le_right _ _) hb)).1
  let W := fun q : Marked k × ℂ => endMap (fun z => P (q.1,z)) q.2⁻¹
  have h₁ := (ContinuousLinearMap.fst ℂ (Marked k) ℂ).analyticAt (p,γ s)
  have h₂ := (ContinuousLinearMap.snd ℂ (Marked k) ℂ).analyticAt (p,γ s)
  have hi : AnalyticAt ℂ (fun q : Marked k × ℂ => q.2⁻¹) (p,γ s) := h₂.inv hz
  have hW : AnalyticAt ℂ W (p,γ s) := hi.mul
    (hp.comp (f := fun q : Marked k × ℂ => (q.1,q.2⁻¹)) (h₁.prod hi)).cexp'
  obtain ⟨L,hl,_,hlog⟩ := logarithm_at
    (show W (p,γ s) ≠ 0 from mul_ne_zero (inv_ne_zero hz) (Complex.exp_ne_zero _))
  let U := fun q => -L (W q)
  have hu : AnalyticAt ℂ U (p,γ s) := (hl.comp hW).neg
  have hd : ∀ᶠ q in 𝓝 (p,γ s), q.2 ≠ 0 ∧
      fiberRate U q = endDifferential k (rootPolynomial q.1.1) q.1.2 q.2 := by
    filter_upwards [hW.continuousAt.eventually hl.eventually_analyticAt,
      hW.continuousAt.eventually (eventually_eventually_nhds.mpr hlog),
      (continuous_fst.tendsto (p,γ s)).eventually he,
      hi.continuousAt.eventually (isOpen_ball.mem_nhds (ho.self_of_nhds γ hγ s hs).2),
      continuous_snd.continuousAt.eventually_ne hz] with q hq hq' hq'' hv hn
    exact ⟨hn,(end_log_deriv (monic_rootPolynomial q.1.1) hn
      (hq''.2.2.1 _ hv).2.1 hq (hq'.mono fun _ h => h.2)).deriv⟩
  refine ⟨U,?_,?_,?_⟩
  · filter_upwards [hu.eventually_analyticAt,hd] with q hq hh
    refine ⟨hq,?_⟩
    rw [hh.2,endDifferential_pow hk (natDegree_rootPolynomial _) _ hh.1]
  · rw [hd.self_of_nhds.2]
    exact he.self_of_nhds.ray_velocity hk (natDegree_rootPolynomial _)
      (monic_rootPolynomial _) hm hγ hR (ho.self_of_nhds γ hγ) s hs
  · have ht := continuous_fst.tendsto (p,γ)
    have ht' := ((continuous_apply s).comp continuous_snd).tendsto (p,γ)
    have hm' := (continuous_fst.tendsto p).eventually (eventually_multiplicity_lt hm)
    filter_upwards [ht.eventually he,ht.eventually ho,ht.eventually hm',
      (ht.prodMk_nhds ht').eventually (hW.continuousAt.eventually hlog)] with q he' ho'' hm'' hv hδ
    have hw := he'.ray_terminal hr hk (natDegree_rootPolynomial _) (monic_rootPolynomial _)
      hm'' hδ hR (ho'' _ hδ) hs
    apply inv_injective
    rw [← hw]
    unfold U
    simp only [Function.comp_apply] at hv
    rw [← Complex.exp_neg,neg_sub,sub_neg_eq_add,Complex.exp_add,hv.2,Complex.ofReal_exp]

end HeunSpectralTrees.Geometry
