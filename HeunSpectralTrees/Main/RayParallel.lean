module

public import HeunSpectralTrees.Main.RayWeight
public import HeunSpectralTrees.Main.RayCancel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A local primitive makes the field parallel on the complement of the rays -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Geometry Set Filter Topology Complex Metric

variable {k : ℕ} {Q : ℂ[X]} {t z : ℂ} {ξ : Fin (k+1) → ℂ}
variable {ι : Type*} [Fintype ι] {Γ : ι → ℝ → ℂ} {c : ι → ℂ} {V : ℂ → ℂ}

theorem rational_weighted (ξ : Fin (k+1) → ℂ) (t : ℂ) (Γ : ι → ℝ → ℂ)
    (c : ι → ℂ) (z : ℂ) :
    rationalPart ξ t (weightedField Γ c) z = ∑ i, c i * rationalPart ξ t (rayField (Γ i)) z := by
  unfold rationalPart weightedField
  simp_rw [← mul_div_assoc,mul_sub,Finset.mul_sum,Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [← mul_div_assoc]
  conv_rhs => rw [← Finset.sum_div,Finset.sum_sub_distrib]

theorem weighted_derivative (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hξ : Q.roots = ↑(List.ofFn ξ)) (c : ι → ℂ)
    (hz : Q.eval z ≠ 0) (ha : ∀ i, z ∉ range (Γ i)) :
    let F := weightedField Γ c
    HasDerivAt F (connection k Q t z * F z + rationalPart ξ t F z) z := by
  intro F
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (field_derivative (hγ i) hk hd hQ hm hq hξ hz (ha i)).const_mul (c i))
  unfold F
  rw [rational_weighted]
  simp only [weightedField,Finset.mul_sum]
  simp only [mul_add,Finset.sum_add_distrib] at h
  simp_rw [mul_left_comm (connection k Q t z) (c _)]
  exact h

theorem parallel_gradient (hk : 0 < k) (ht : z ≠ t) (hz : Q.eval z ≠ 0)
    (hv : AnalyticAt ℂ V z) (he : ∀ᶠ w in 𝓝 z, V w ^ k * (w-t) = Q.eval w) :
    HasDerivAt V (-(connection k Q t z)*V z) z := by
  have heq : (fun w => V w ^ k * (w-t)) =ᶠ[𝓝 z] fun w => Q.eval w := he
  have hd := ((hv.differentiableAt.hasDerivAt.pow k).fun_mul
    ((hasDerivAt_id' z).sub_const t)).congr_of_eventuallyEq heq.symm
  rw [mul_one] at hd
  have h₁ := hd.deriv.symm
  rw [Polynomial.deriv] at h₁
  have hx := sub_ne_zero.mpr ht
  rw [← show deriv V z = -(connection k Q t z)*V z from
    frame_gradient hk hx hz ((eq_div_iff hx).mpr he.self_of_nhds) h₁]
  exact hv.differentiableAt.hasDerivAt

theorem parallel_primitive (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hξ : Q.roots = ↑(List.ofFn ξ)) (c : ι → ℂ)
    (ht : z ≠ t) (hz : Q.eval z ≠ 0)
    (hv : AnalyticAt ℂ V z) (he : ∀ᶠ w in 𝓝 z, V w ^ k * (w-t) = Q.eval w) :
    let F := weightedField Γ c
    let D := rationalPart ξ t F
    ∃ G : ℂ → ℂ, ∀ᶠ w in 𝓝 z, HasDerivAt G (V w * D w) w ∧
      ((∀ i, w ∉ range (Γ i)) → HasDerivAt (fun y => V y * F y - G y) 0 w) := by
  intro F D
  have ha : AnalyticAt ℂ (fun w => V w * D w) z := hv.mul (rational_analytic hξ ht hz F)
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff_ball.mp ha.eventually_analyticAt
  have h : DifferentiableOn ℂ (fun w => V w * D w) (ball z r) :=
    fun w hw => (hb w hw).differentiableAt.differentiableWithinAt
  obtain ⟨G,_,hG⟩ := h.isExactOn_ball.with_val_at z 0
  refine ⟨G,?_⟩
  filter_upwards [ball_mem_nhds z hr,continuousAt_id.eventually_ne ht,
    Q.continuous.continuousAt.eventually_ne hz,hv.eventually_analyticAt,
    eventually_eventually_nhds.mpr he] with w hw h₁ h₂ h₃ h₄
  refine ⟨hG w hw,fun h₅ => ?_⟩
  change w ≠ t at h₁
  have hV := parallel_gradient hk h₁ h₂ h₃ h₄
  have hF := weighted_derivative hγ hk hd hQ hm hq hξ c h₂ h₅
  change HasDerivAt F (connection k Q t w * F w + D w) w at hF
  convert (hV.fun_mul hF).sub (hG w hw) using 1
  ring

end HeunSpectralTrees.Energy
