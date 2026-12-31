module

public import HeunSpectralTrees.Geometry.MeanChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A local primitive at a simple pole of the differential's k-th power
-/

@[expose] public section

open Filter Topology Set Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {B : ℂ → ℂ}

theorem shifted_euler {b : ℝ} (hb : 0 < b) (hB : AnalyticAt ℂ B 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
      ∀ᶠ z in 𝓝 (0:ℂ), (b:ℂ)*G z + z*deriv G z = B z := by
  have hf : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ deriv B q.2) (0,0) :=
    hB.deriv.comp (f := fun p : ℂ × ℂ ↦ p.2) (x := (0,0)) ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (0,0))
  obtain ⟨H,hH,he⟩ := powerMean_chart hf hb.le
  let J := fun z : ℂ ↦ H (0,z)
  have hj : AnalyticAt ℂ J 0 := analytic_at_slice hH
  have he' : ∀ᶠ z in 𝓝 (0:ℂ), (b+1:ℂ)*J z + z*deriv J z = deriv B z :=
    (show Tendsto (fun z : ℂ ↦ ((0:ℂ),z)) (𝓝 0) (𝓝 (0,0)) from
      tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he
  let G := fun z ↦ (B z - z*J z)/(b:ℂ)
  have hn := Complex.ofReal_ne_zero.mpr hb.ne'
  refine ⟨G,(hB.sub (analyticAt_id.mul hj)).div analyticAt_const hn,?_⟩
  filter_upwards [he',hB.eventually_analyticAt,hj.eventually_analyticAt] with z hz hz' hj'
  have hd : HasDerivAt G ((deriv B z - (1*J z + z*deriv J z))/(b:ℂ)) z :=
    (hz'.differentiableAt.hasDerivAt.sub
      ((hasDerivAt_id' z).mul hj'.differentiableAt.hasDerivAt)).div_const _
  rw [hd.deriv]
  unfold G
  rw [← hz]
  field_simp
  ring

theorem tip_euler (hk : 2 ≤ k) (hB : AnalyticAt ℂ B 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
      ∀ᶠ z in 𝓝 (0:ℂ), ((k-1:ℕ):ℂ)*G z + (k:ℂ)*z*deriv G z = (k:ℂ)*B z := by
  have hk' : 0 < k-1 := by omega
  have hk'' : 0 < k := by omega
  obtain ⟨G,hG,he⟩ := shifted_euler (b := ((k-1:ℕ):ℝ)/k)
    (div_pos (Nat.cast_pos.mpr hk') (Nat.cast_pos.mpr hk'')) hB
  refine ⟨G,hG,?_⟩
  filter_upwards [he] with z hz
  rw [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast] at hz
  have hn : (k:ℂ) ≠ 0 := by exact_mod_cast hk''.ne'
  rw [← hz]
  field_simp

end HeunSpectralTrees.Selection
