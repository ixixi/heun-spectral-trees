module

public import HeunSpectralTrees.Geometry.Growth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform additive comparison out to infinity -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {a t u x : ℂ} {e r d B : ℝ}

def distanceAllowance (e s : ℝ) : ℝ := e + s + e * (1-1/(1+max 0 s))

theorem distanceAllowance_continuous (e : ℝ) : Continuous (distanceAllowance e) := by
  unfold distanceAllowance
  have h (x : ℝ) : 1+max 0 x ≠ 0 := by positivity
  fun_prop (disch := exact h _)

theorem distanceAllowance_bounds (he : 0 < e) (hd : 0 ≤ d) :
    e + d ≤ distanceAllowance e d ∧ distanceAllowance e d ≤ e+e+d := by
  unfold distanceAllowance
  rw [max_eq_right hd]
  have h : 0 ≤ 1-1/(1+d) := sub_nonneg.mpr
    ((div_le_iff₀ (by positivity : 0 < 1+d)).mpr (by linarith))
  exact ⟨le_add_of_nonneg_right (mul_nonneg he.le h),by
    linarith [mul_pos he (by positivity : 0 < 1/(1+d))]⟩

theorem distanceAllowance_slope (he : 0 < e) (hd : 0 ≤ d) :
    ∀ᶠ s in 𝓝[>] d,
      distanceAllowance e d + (1+e/(2*(1+d)^2))*(s-d) ≤ distanceAllowance e s := by
  filter_upwards [Ioo_mem_nhdsGT (lt_add_one d)] with s hs
  unfold distanceAllowance
  rw [max_eq_right hd,max_eq_right (hd.trans hs.1.le)]
  have h : 0 < 1+s := by linarith [hs.1]
  have hs' : (1+d)*(1+s) ≤ 2*(1+d)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hs.2.le (show 0 ≤ 1+d by positivity)]
  have hpos := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left he.le (by positivity) hs') (sub_nonneg.mpr hs.1.le)
  have heq : e / ((1+d)*(1+s)) * (s-d) = e*(1/(1+d)-1/(1+s)) := by
    field_simp
    ring
  rw [heq] at hpos
  linarith

theorem far_slope (_he : 0 < e) (hB : 0 < B) (hr : 0 < r)
    (hx : r < ‖x-a‖) (ht : ‖t-a‖ ≤ r/2)
    (hδ : ‖t-a‖ + ‖u-a‖ ≤ e/(16*B*(1+1/r)))
    (hd : (1+d)^2 ≤ 4*B*(1+‖x-a‖)) (hd' : 0 ≤ d) :
    ∀ᶠ y in 𝓝 x, ‖y-u‖ ≤ (1+e/(2*(1+d)^2))*‖y-t‖ := by
  have htx : ‖x-a‖ < 2*‖x-t‖ := by linarith [norm_sub_triangle x t a]
  have hc : ContinuousAt (fun y => 2*‖y-t‖) x :=
    continuousAt_const.mul (continuousAt_id.sub continuousAt_const).norm
  filter_upwards [hc.eventually (lt_mem_nhds htx)] with y hy
  have h₀ : 1+‖x-a‖ ≤ (1+1/r)*‖x-a‖ := by
    rw [add_mul,one_mul,one_div,← div_eq_inv_mul]
    linarith [(one_le_div hr).mpr hx.le]
  have h₁ : 2*(1+d)^2 ≤ 16*B*(1+1/r)*‖y-t‖ := by
    have h₂ := h₀.trans (mul_le_mul_of_nonneg_left hy.le (by positivity))
    linarith [mul_le_mul_of_nonneg_left h₂ hB.le]
  have h₃ : ‖t-a‖ + ‖u-a‖ ≤ e/(2*(1+d)^2)*‖y-t‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 2*(1+d)^2)]
    apply (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ ‖t-a‖+‖u-a‖)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hδ) (norm_nonneg _)
  have h₄ := norm_sub_triangle y a u
  rw [norm_sub_rev a u] at h₄
  linarith [norm_sub_triangle y t a]

theorem compare_marks_additive (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (a : ℂ) (he : 0 < e) :
    ∃ δ > (0:ℝ), ∀ t u : ℂ, ‖t-a‖ ≤ δ → ‖u-a‖ ≤ δ →
      ∀ w, distanceTo k Q u a {w} ≤ e + distanceTo k Q t a {w} := by
  let b := e/2
  have hb := half_pos he
  obtain ⟨B,hB,hgrowth⟩ := distance_growth hk hd hQ hm a
  obtain ⟨r,hr,hsmall⟩ := uniform_disk hk hd hm a a hb
  obtain ⟨η,hη,hcomp⟩ := compare_marks hk hd hQ hm a zero_lt_one one_lt_two
  let δ := min (min 1 η) (min (r/2) ((b/(16*B*(1+1/r)))/2))
  have hδ : 0 < δ := by unfold δ b; positivity
  refine ⟨δ,hδ,fun t u ht hu w => ?_⟩
  have hprof : ∀ x : ℂ, let d := distanceTo k Q t a {x}
      distanceTo k Q u a {x} < distanceAllowance b d ∨
      ∃ C : ℝ, 1 ≤ C ∧ (∀ᶠ y in 𝓝 x, ‖y-u‖ ≤ C * ‖y-t‖) ∧
        ∀ᶠ s in 𝓝[>] d, distanceAllowance b d + C*(s-d) ≤ distanceAllowance b s := by
    intro x d
    have h₀ : 0 ≤ d := distanceTo_nonneg _ _ _ _ _
    obtain ⟨ht₁,ht₂⟩ := le_min_iff.mp ht
    obtain ⟨hu₁,hu₂⟩ := le_min_iff.mp hu
    rcases le_or_gt ‖x-a‖ r with hx|hx
    · have hl := hsmall u (le_min_iff.mp hu₁).1 x hx
      exact Or.inl (hl.trans_le ((le_add_of_nonneg_right h₀).trans
        (distanceAllowance_bounds hb h₀).1))
    have hcoarse : d ≤ 1+2*distanceTo k Q a a {x} :=
      hcomp a t (by simpa using hη.le) (le_min_iff.mp ht₁).2 a x
    have hsq : (1+d)^2 ≤ 4*B*(1+‖x-a‖) := by
      have h₁ := (sq_le_sq₀ (show 0 ≤ 1+d by positivity) (by
        have : 0 ≤ distanceTo k Q a a {x} := distanceTo_nonneg _ _ _ _ _
        positivity : 0 ≤ 1+(1+2*distanceTo k Q a a {x}))).mpr (add_le_add le_rfl hcoarse)
      linarith [hgrowth x]
    have hsum := add_le_add (le_min_iff.mp ht₂).2 (le_min_iff.mp hu₂).2
    rw [add_halves] at hsum
    exact Or.inr ⟨_,le_add_of_nonneg_right (by positivity),
      far_slope hb hB hr hx (le_min_iff.mp ht₂).1 hsum hsq h₀,
      distanceAllowance_slope hb h₀⟩
  have h := distance_profile hk hd hQ hm (distanceAllowance_continuous b)
    ((show 0 ≤ b+0 by unfold b; positivity).trans (distanceAllowance_bounds hb le_rfl).1)
    hprof w
  exact h.trans ((distanceAllowance_bounds hb (distanceTo_nonneg _ _ _ _ _)).2.trans_eq
    (by rw [add_halves]))

end HeunSpectralTrees.Geometry
