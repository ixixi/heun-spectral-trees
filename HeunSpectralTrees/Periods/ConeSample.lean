module

public import HeunSpectralTrees.Periods.ConeNeighborhood
public import HeunSpectralTrees.Periods.ConeMiddle

/-! # The primitive takes a constant value at a continued initial sample -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ : ℝ → ℂ} {x : ℝ}
    {U V : ℂ × ℂ → ℂ} {g : Marked k → ℂ}

theorem coneRay_sample (hγ : RayAt p γ) (hk : 2 ≤ k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k) (hx : 0 < x)
    (hg : AnalyticAt ℂ g p) (hbase : g p = γ x)
    (hu : ∀ᶠ a in 𝓝 (p.2,γ x), AnalyticAt ℂ U a ∧ coneIdentity k (rootPolynomial p.1) U a)
    (h₀ : ∀ s : ℂ, U (s,s) = 0)
    (he : ∀ᶠ s in 𝓝 p.2, U (s,g (markSlice p s)) = U (p.2,γ x))
    (hcal : coneRay k U p.2 γ p.2 x = (x:ℂ))
    (hv : LiftChart k (rootPolynomial p.1) p.2 (γ x) (deriv γ x)⁻¹ V) :
    ∀ᶠ s in 𝓝 p.2, coneRay k U p.2 γ s x +
      (V (s,g (markSlice p s))-V (s,γ x)) = (x:ℂ) := by
  have hk' : 0 < k := by omega
  have hd := natDegree_rootPolynomial p.1
  have hn := inv_ne_zero (hγ.velocity_ne_zero hk' hd (monic_rootPolynomial p.1) hm hx)
  obtain ⟨ha,hq⟩ := hγ.regular hk' hd hm hx
  obtain ⟨hb,hb'⟩ := coneExtension_chart hk' hq ha hu h₀ hv
  let B := coneExtension k U V
  have hg' : Tendsto (fun s => g (markSlice p s)) (𝓝 p.2) (𝓝 (γ x)) := by
    rw [← hbase]
    exact hg.continuousAt.tendsto.comp (markSlice_at p)
  have h₁ : Tendsto (fun s => (s,g (markSlice p s))) (𝓝 p.2) (𝓝 (p.2,γ x)) :=
    tendsto_id.prodMk_nhds hg'
  have h₂ : Tendsto (fun s => (s,γ x)) (𝓝 p.2) (𝓝 (p.2,γ x)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have h₃ : Tendsto (fun s => (s,x)) (𝓝 p.2) (𝓝 (p.2,x)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have h₄ := agree_power hk' hn hv.at_fixed ((liftSpeed_joint hγ hk' hm hx).comp h₃)
    (by filter_upwards [h₂.eventually hv.cover] with s hs
        exact hs.trans (liftSpeed_power hγ hk hm hx s).symm)
  have h₅ : ∀ᶠ s in 𝓝 p.2, B (s,γ x) = coneRay k U p.2 γ s x := by
    filter_upwards [h₄] with s hs
    exact congrArg (flatPrimitive k _ _) hs
  have hb₀ := h₅.self_of_nhds.trans hcal
  have h₆ : Tendsto (fun s => B (s,g (markSlice p s))) (𝓝 p.2) (𝓝 (x:ℂ)) := by
    rw [← hb₀]
    exact hb.smooth.continuousAt.tendsto.comp h₁
  have h₇ := agree_power hk' (ofReal_ne_zero.mpr hx.ne') h₆ tendsto_const_nhds
    (by filter_upwards [h₁.eventually hb',he] with s hs he'
        exact hs.trans ((congrArg (· ^ (k+1)) he').trans (hb'.self_of_nhds.symm.trans
          (congrArg (· ^ k) hb₀))))
  filter_upwards [h₅,h₇,hv.displacement hb hk' hn hg'] with s hs ht hv'
  rw [hv',← hs,add_comm,sub_add_cancel]
  exact ht

end HeunSpectralTrees.Periods
