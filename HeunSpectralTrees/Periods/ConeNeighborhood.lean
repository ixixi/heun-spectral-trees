module

public import HeunSpectralTrees.Periods.ConeBase
public import HeunSpectralTrees.Periods.LiftAlong

/-! # Extending the cone primitive past the last point of the initial chart -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {t z y : ℂ} {Q : ℂ[X]} {U V : ℂ × ℂ → ℂ}

def coneExtension (k : ℕ) (U V : ℂ × ℂ → ℂ) (q : ℂ × ℂ) :=
  flatPrimitive k (U q) (dz U q) (dz V q)

theorem coneExtension_chart (hk : 0 < k) (hq : Q.eval z ≠ 0) (hn : z ≠ t)
    (hu : ∀ᶠ a in 𝓝 (t,z), AnalyticAt ℂ U a ∧ coneIdentity k Q U a)
    (h₀ : ∀ s : ℂ, U (s,s) = 0)
    (hv : LiftChart k Q t z y V) :
    LiftChart k Q t z y (coneExtension k U V) ∧
    ∀ᶠ a in 𝓝 (t,z), coneExtension k U V a ^ k = U a ^ (k+1) := by
  let B := coneExtension k U V
  have ha := hu.self_of_nhds.1
  have hd := cone_nondegenerate hk hq ha (hu.mono fun _ h => h.2) (h₀ _)
  have he : AnalyticAt ℂ B (t,z) :=
    (ha.mul (dz_analytic hv.smooth)).div (analyticAt_const.mul (dz_analytic ha))
      (mul_ne_zero (ofReal_ne_zero.mpr (coneExponent_pos k).ne') hd)
  have hp : ∀ᶠ a in 𝓝 (t,z), B a ^ k = U a ^ (k+1) := by
    filter_upwards [hu,hv.cover,(dz_analytic ha).continuousAt.eventually_ne hd] with a hu' ha' hd'
    exact cone_lift_power hd' hu'.2 ha'
  have hh : ∀ᶠ a in 𝓝 (t,z), dz B a = dz V a := by
    filter_upwards [hu,he.eventually_analyticAt,eventually_eventually_nhds.mpr hp,
      (dz_analytic ha).continuousAt.eventually_ne hd,ha.continuousAt.eventually_ne
        (cone_nonzero hn hq hu.self_of_nhds.2)] with a hu' hb hp' hd' hn'
    have hi : Tendsto (fun u : ℂ => (a.1,u)) (𝓝 a.2) (𝓝 a) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have h₂ : HasDerivAt (fun u => U (a.1,u)) (dz U a * 1) a.2 := by
      rw [mul_one]
      exact (analytic_at_slice hu'.1).differentiableAt.hasDerivAt
    have h₁ := flatPrimitive_deriv (u := fun u => U (a.1,u)) (x := a.2) (Y := dz V a) hk hn' hd'
      (analytic_at_slice hb).differentiableAt h₂ rfl (hi.eventually hp')
    rw [mul_one] at h₁
    exact h₁.deriv
  refine ⟨⟨he,hh.self_of_nhds.trans hv.value,?_⟩,hp⟩
  filter_upwards [hh,hv.cover] with a he' ha'
  exact (congrArg (· ^ k) he').trans ha'

theorem LiftChart.at_fixed (hv : LiftChart k Q t z y V) :
    Tendsto (fun s => dz V (s,z)) (𝓝 t) (𝓝 y) := by
  rw [← hv.value]
  exact (dz_analytic hv.smooth).continuousAt.tendsto.comp
    (tendsto_id.prodMk_nhds tendsto_const_nhds)

end HeunSpectralTrees.Periods
