module

public import HeunSpectralTrees.Geometry.PolarEnd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The inner distance on a circle, including both sides of the slit -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

open Real
variable {k m : ℕ}

theorem extend_signed_le {θ : ℝ} {A B : ℝ → ℝ} (hA : Continuous A) (hB : Continuous B)
    (h : ∀ θ ∈ Ioo (-π) π, θ ≠ 0 → A θ ≤ B θ) (hθ : θ ∈ Icc (-π) π) :
    A θ ≤ B θ := by
  refine closure_minimal (s := Ioo (-π) 0 ∪ Ioo 0 π) ?_ (isClosed_le hA hB) ?_
  · rintro t (ht|ht)
    · exact h _ ⟨ht.1,ht.2.trans Real.pi_pos⟩ ht.2.ne
    · exact h _ ⟨(neg_neg_of_pos Real.pi_pos).trans ht.1,ht.2⟩ ht.1.ne'
  · rw [closure_union,closure_Ioo (neg_ne_zero.mpr Real.pi_pos.ne'),closure_Ioo Real.pi_pos.ne]
    rcases le_total θ 0 with h₁|h₁
    · exact Or.inl ⟨hθ.1,h₁⟩
    · exact Or.inr ⟨h₁,hθ.2⟩

def polarPower (a R θ : ℝ) : ℂ := ↑(R^a / a : ℝ) * phase (a*θ)

theorem polarPower_continuous (a R : ℝ) : Continuous (polarPower a R) :=
  continuous_const.mul (continuous_phase.comp (continuous_const.mul continuous_id))

theorem inner_polar_estimate (hk : 0 < k) (hm : m < k)
    (ha : collisionExponent k m < 1) :
    ∃ C > (0:ℝ), ∀ᶠ R : ℝ in atTop, ∀ θ ∈ Icc (-π) π,
      |innerDistance k m 1 ((R:ℂ)*phase θ) -
        ‖polarPower (collisionExponent k m) R θ - innerConstant k m‖| ≤
          C * R ^ (collisionExponent k m-1) := by
  obtain ⟨F,hF,h₀⟩ := inner_primitive hk m
  obtain ⟨B,hB,r,hr,c,hc⟩ := inner_power_expansion hk hm ha hF
  obtain ⟨_,h⟩ := power_constant hk hm ha hF h₀ hB hr hc
  subst c
  let C := ‖B 0‖+1
  have hC : ‖B 0‖ < C := lt_add_one _
  obtain ⟨ρ,hρ,h₁⟩ := Metric.eventually_nhds_iff_ball.mp
    (hB.continuousAt.norm.eventually (gt_mem_nhds hC))
  refine ⟨C,(norm_nonneg _).trans_lt hC,?_⟩
  filter_upwards [eventually_gt_atTop r,eventually_gt_atTop ρ⁻¹] with R hR hR'
  have hp := (zero_lt_one.trans hr).trans hR
  intro θ hθ
  refine extend_signed_le
    (((inner_polar_continuous hk hm R).sub
      ((polarPower_continuous _ R).sub continuous_const).norm).abs)
    continuous_const ?_ hθ
  intro t ht ht'
  let z := (R:ℂ)*phase t
  have hn : ‖z‖ = R := norm_polar hp _
  have hz : z.im ≠ 0 := nonreal_polar hp ht ht'
  have he : z ∈ exteriorSlit r := ⟨by rwa [hn],Or.inr hz⟩
  have hu : ‖B z⁻¹‖ ≤ C := le_of_lt (h₁ _ (by
    rw [mem_ball,dist_zero_right,norm_inv,hn,inv_lt_comm₀ hp hρ]
    exact hR'))
  let a := collisionExponent k m
  have h₂ : F z - (polarPower a R t - innerConstant k m) = z^((a:ℂ)-1) * B z⁻¹ := by
    rw [hc _ he,innerPowerMain,polarPower,Complex.ofReal_div]
    unfold z a
    rw [cpow_polar hp ht]
    ring
  change |innerDistance k m 1 z - ‖polarPower a R t - innerConstant k m‖| ≤ C*R^(a-1)
  rw [inner_distance_developed hk hm hF h₀ hz]
  apply (abs_norm_sub_norm_le _ _).trans
  rw [h₂,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_cpow_real,hn,mul_comm]
  exact mul_le_mul_of_nonneg_right hu (Real.rpow_nonneg hp.le _)

end HeunSpectralTrees.Geometry
