module

public import HeunSpectralTrees.Selection.RankChain
public import HeunSpectralTrees.Selection.RankIntegral
import Mathlib.Tactic.Ring

/-!
# The initial variation from the cone tip
-/

@[expose] public section

open Polynomial Filter Topology Set MeasureTheory
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {p : Marked k} {s : ℝ} {γ : ℝ → ℂ}
    {U : Marked k × ℂ → ℂ} {g : Marked k → ℂ}

theorem initial_variation (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (ht : (rootPolynomial p.1).eval p.2 ≠ 0)
    (hs : 0 < s) (hg : AnalyticAt ℂ g p) (hbase : g p = γ s)
    (hzero : ∀ q, U (q,q.2) = 0)
    (hu : ∀ t ∈ Icc 0 s, ∀ᶠ z in 𝓝 (p,γ t), AnalyticAt ℂ U z ∧
      (coneExponent k:ℂ)^k * U z * deriv (fun w => U (z.1,w)) z.2 ^ k =
        (z.2-z.1.2) / (rootPolynomial z.1.1).eval z.2)
    (he : ∀ᶠ q in 𝓝 p, U (q,g q) = U (p,γ s)) (v : Marked k) :
    (k:ℂ) * (fderiv ℂ g p v / deriv γ s) = -(∫ r in (0:ℝ)..s, fieldVariation p v (γ r)) := by
  let a := (coneExponent k:ℂ)^k
  have hu' (r) (hr : r ∈ Ioc 0 s) :
      ∀ᶠ z in 𝓝 (p,γ r), a * U z ^ 1 * verticalPartial U z.1 z.2 ^ k =
        (z.2-z.1.2)/(rootPolynomial z.1.1).eval z.2 := by
    filter_upwards [hu r (Ioc_subset_Icc_self hr)] with z hz
    rw [pow_one]
    exact hz.2
  have h (r) (hr : r ∈ Ioc 0 s) := sampleShift_derivative hγ hk hm hr.1
    (hu r (Ioc_subset_Icc_self hr)).self_of_nhds.1 (hu' r hr) v
  have h₀ := hu 0 (left_mem_Icc.mpr hs.le)
  rw [hγ.1 0 le_rfl] at h₀
  have hstart := sampleShift_start hγ hk hm h₀.self_of_nhds.1 (hzero p)
    (a := a) (h₀.mono fun _ hx ↦ hx.2) v
  have hstop := (h s (right_mem_Ioc.mpr hs)).continuousAt.continuousWithinAt (s := Iio s)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hs
    (fun r hr ↦ h r (Ioo_subset_Ioc_self hr)) (variation_interval hγ hk hm ht v le_rfl hs.le)
    hstart hstop
  have hn := (chart_speed_log hγ hk hm hs (hu s (right_mem_Icc.mpr hs.le)).self_of_nhds.1
    (hu' s (right_mem_Ioc.mpr hs))).2.1
  have ht' := (marked_line p v).continuousAt.tendsto
  rw [zero_smul,add_zero] at ht'
  have hconst := (hasDerivAt_const (0:ℂ) (U (p,γ s))).congr_of_eventuallyEq
    (f₁ := fun x : ℂ ↦ U (p+x • v,g (p+x • v))) (ht'.eventually he)
  have hc := (speed_chain hg hbase (hu s (right_mem_Icc.mpr hs.le)).self_of_nhds.1 hn v).unique hconst
  have hsum := (mul_eq_zero.mp hc).resolve_left hn
  rw [hi,sub_zero,eq_neg_of_add_eq_zero_right hsum,mul_neg]

end HeunSpectralTrees.Selection
