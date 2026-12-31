module

public import HeunSpectralTrees.Periods.ConePath
public import HeunSpectralTrees.Periods.LiftAlong

/-! # The cone primitive along the positive-time part of the original ray -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ : ℝ → ℂ} {r R x : ℝ} {s : ℂ}
    {U : ℂ × ℂ → ℂ}

def coneRay (k : ℕ) (U : ℂ × ℂ → ℂ) (t : ℂ) (γ : ℝ → ℂ) (s : ℂ) :=
  coneAlong k U s γ (liftSpeed k t γ s)

theorem liftSpeed_diff (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k) (hx : 0 < x)
    (hu : shiftFactor p.2 s γ x ∈ slitPlane) :
    DifferentiableAt ℝ (liftSpeed k p.2 γ s) x := by
  have hd := natDegree_rootPolynomial p.1
  have hn := hγ.velocity_ne_zero hk hd (monic_rootPolynomial p.1) hm hx
  have h₀ := (hγ.regular hk hd hm hx).1
  have hf : DifferentiableAt ℝ (shiftFactor p.2 s γ) x :=
    (differentiableAt_const _).sub ((differentiableAt_const _).mul
      (((hγ.differentiableAt hk hd hm hx).sub_const _).inv (sub_ne_zero.mpr h₀)))
  exact ((hγ.acceleration hk hd hm hx).inv hn).mul
    ((((hasDerivAt_id' _).cpow_const (c := (k:ℂ)⁻¹) hu).comp x hf.hasDerivAt).differentiableAt)

theorem coneRay_deriv (hγ : RayAt p γ) (hk : 2 ≤ k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k) (hx : 0 < x)
    (hu : ∀ᶠ a in 𝓝 (p.2,γ x), AnalyticAt ℂ U a ∧ coneIdentity k (rootPolynomial p.1) U a)
    (h₀ : ∀ s : ℂ, U (s,s) = 0) :
    ∀ᶠ u : ℂ × ℝ in 𝓝 (p.2,x), HasDerivAt (coneRay k U p.2 γ u.1)
      (shiftSpeed k p.2 γ u.1 u.2) u.2 := by
  have hk' : 0 < k := by omega
  have hd := natDegree_rootPolynomial p.1
  have hv : Tendsto (fun a : ℂ × ℝ => (a.1,γ a.2)) (𝓝 (p.2,x)) (𝓝 (p.2,γ x)) :=
    continuous_fst.continuousAt.tendsto.prodMk_nhds (hγ.2.1.comp continuous_snd).continuousAt.tendsto
  have hn := ((hγ.2.1.comp continuous_snd).continuousAt.sub
    (continuousAt_fst (p := (p.2,x)))).eventually_ne
      (sub_ne_zero.mpr (hγ.regular hk' hd hm hx).1)
  filter_upwards [hv.eventually (eventually_eventually_nhds.mpr hu),hn,
    (continuous_snd.tendsto (p.2,x)).eventually (lt_mem_nhds hx),
    (shiftFactor_joint hγ hk' hm hx).eventually
      (isOpen_slitPlane.eventually_mem one_mem_slitPlane)] with a ha hn' ha' hsl
  have hv' := (hγ.regular hk' hd hm ha').2
  have hD := cone_nondegenerate hk' hv' ha.self_of_nhds.1 (ha.mono fun _ h => h.2) (h₀ a.1)
  rw [← liftSpeed_eq hγ hk' hm ha' a.1]
  apply coneAlong_deriv (z := γ) (y := liftSpeed k p.2 γ a.1) hk' (sub_ne_zero.mp hn') hv' hD
    ha.self_of_nhds.1 (hγ.differentiableAt hk' hd hm ha') (liftSpeed_diff hγ hk' hm ha' hsl)
  · have g : Tendsto (fun u => (a.1,γ u)) (𝓝 a.2) (𝓝 (a.1,γ a.2)) :=
      tendsto_const_nhds.prodMk_nhds hγ.2.1.continuousAt.tendsto
    exact g.eventually (ha.mono fun _ h => h.2)
  filter_upwards [lt_mem_nhds ha'] with u hu'
  exact liftSpeed_power hγ hk hm hu' _

theorem coneRay_integral (hγ : RayAt p γ) (hk : 2 ≤ k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k) (hr : 0 < r) (hR : r ≤ R)
    (hu : ∀ x ∈ Icc r R, ∀ᶠ a in 𝓝 (p.2,γ x),
      AnalyticAt ℂ U a ∧ coneIdentity k (rootPolynomial p.1) U a)
    (h₀ : ∀ s : ℂ, U (s,s) = 0) :
    ∀ᶠ s in 𝓝 p.2, (∫ x in r..R, shiftSpeed k p.2 γ s x) =
      coneRay k U p.2 γ s R-coneRay k U p.2 γ s r := by
  have h : ∀ᶠ s in 𝓝 p.2, ∀ x ∈ Icc r R,
      HasDerivAt (coneRay k U p.2 γ s) (shiftSpeed k p.2 γ s x) x :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun x hx =>
      coneRay_deriv hγ hk hm (hr.trans_le hx.1) (hu _ hx) h₀
  filter_upwards [h,shiftSpeed_integrable hγ (by omega) hm hr hR] with s hs hi
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := coneRay k U p.2 γ s)
    (by rw [uIcc_of_le hR];exact hs) hi

end HeunSpectralTrees.Periods
