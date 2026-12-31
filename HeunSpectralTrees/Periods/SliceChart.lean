module

public import HeunSpectralTrees.Periods.LiftChart
public import HeunSpectralTrees.Periods.ShiftedSpeed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Restriction and normalization of a regular moving chart -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ : ℝ → ℂ} {r R x : ℝ} {s z : ℂ}
    {U : Marked k × ℂ → ℂ} {V : ℂ × ℂ → ℂ}

def markSlice (p : Marked k) (s : ℂ) : Marked k := (p.1,s)

def planeSlice (p : Marked k) (a : ℂ × ℂ) := (markSlice p a.1,a.2)

def regularSlice (p : Marked k) (U : Marked k × ℂ → ℂ) (M : ℂ) (a : ℂ × ℂ) :=
  U (planeSlice p a) / M

theorem markSlice_analytic (p : Marked k) (s : ℂ) : AnalyticAt ℂ (markSlice p) s :=
  analyticAt_const.prod analyticAt_id

theorem planeSlice_analytic (p : Marked k) (a : ℂ × ℂ) :
    AnalyticAt ℂ (planeSlice p) a :=
  ((markSlice_analytic p a.1).comp (f := Prod.fst) analyticAt_fst).prod analyticAt_snd

theorem planeSlice_at (p : Marked k) (z : ℂ) :
    Tendsto (planeSlice p) (𝓝 (p.2,z)) (𝓝 (p,z)) :=
  (planeSlice_analytic p _).continuousAt.tendsto

theorem markSlice_at (p : Marked k) : Tendsto (markSlice p) (𝓝 p.2) (𝓝 p) :=
  (markSlice_analytic p _).continuousAt.tendsto

theorem dz_regularSlice (p : Marked k) (U : Marked k × ℂ → ℂ) (M : ℂ) (a : ℂ × ℂ) :
    dz (regularSlice p U M) a = verticalPartial U (markSlice p a.1) a.2 / M := by
  unfold dz regularSlice planeSlice verticalPartial
  exact deriv_div_const M

theorem regularSlice_chart (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (ht : (rootPolynomial p.1).eval p.2 ≠ 0) (hr : 0 < r) (hR : r ≤ R)
    (hu : ∀ x ∈ Icc r R, ∀ᶠ z in 𝓝 (p,γ x), AnalyticAt ℂ U z ∧
      deriv (fun w => U (z.1,w)) z.2 ^ k =
        (z.2-z.1.2) / (rootPolynomial z.1.1).eval z.2) (hx : x ∈ Icc r R) :
    LiftChart k (rootPolynomial p.1) p.2 (γ x) (deriv γ x)⁻¹
      (regularSlice p U (chartSpeed U p γ r)) := by
  let M := chartSpeed U p γ r
  obtain ⟨hn,hx',_⟩ := regular_variation hγ hk hm ht hr hx.1
    (fun x h => hu _ (Icc_subset_Icc_right hx.2 h)) 0
  have he : M^k = 1 := by
    have hh := chart_speed_power hγ hk hm hr (U := U) (m := 0) (a := 1)
      (by rw [pow_zero,one_mul,one_mul]; exact (hu r (left_mem_Icc.mpr hR)).self_of_nhds.2)
    simpa [M] using hh
  refine ⟨?_,?_,?_⟩
  · exact ((hu x hx).self_of_nhds.1.comp (f := planeSlice p)
      (x := (p.2,γ x)) (planeSlice_analytic p _)).div analyticAt_const hn
  · rw [dz_regularSlice,div_eq_iff hn,← hx',chartSpeed]
    have hv := hγ.velocity_ne_zero hk (natDegree_rootPolynomial p.1)
      (monic_rootPolynomial p.1) hm (hr.trans_le hx.1)
    rw [mul_comm (verticalPartial _ _ _),inv_mul_cancel_left₀ hv]
    rfl
  filter_upwards [(planeSlice_at p _).eventually (hu _ hx)] with a ha
  rw [dz_regularSlice,div_pow,he,div_one]
  exact ha.2

end HeunSpectralTrees.Periods
