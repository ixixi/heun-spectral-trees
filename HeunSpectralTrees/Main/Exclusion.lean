module

public import HeunSpectralTrees.Main.ShellCircle
public import HeunSpectralTrees.Main.NoTurn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A minimizing ray from a distant tip stays outside its initial circle -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Filter Topology Bornology Metric Set Geometry
variable {k : ℕ} (A : Operator k)

theorem inner_penalty_at (hm : ∀ z, (A.Q k).rootMultiplicity z < k)
    {R b C : ℝ} {t : ℂ} (hr : 0 ≤ R+b)
    (hn : ∀ y : ℂ, b ≤ ‖y‖ → (A.Q k).eval y ≠ 0)
    (hC : ∀ y : ℂ, ‖y‖ ≤ R+b+1+R → ‖(A.Q k).eval y‖ ≤ C)
    (ht : R+b+1+R+(121:ℝ)^k * |C| ≤ ‖t‖) :
    ∀ z : ℂ, ‖z‖ ≤ R → ∀ w : ℂ, ‖w‖ = ‖t‖ →
      121 ≤ distanceTo k (A.Q k) t z {w} := by
  let Q := A.Q k
  let r := R + b
  let B := r+1+R
  let D := (121:ℝ)^k * |C|
  have hD : 0 ≤ D := by unfold D; positivity
  change B+D ≤ ‖t‖ at ht
  change 0 ≤ r at hr
  intro z hz w hw
  have hd : r+1 ≤ ‖w-z‖ := by
    have h := norm_sub_norm_le w z
    unfold B at ht
    linarith
  have hf (y : ℂ) (hy : r < ‖y-z‖) (hy' : ‖y-z‖ < r+1) : 121 ≤ density k Q t y := by
    have hy₁ : ‖y‖ ≤ B := by
      have h := norm_sub_norm_le y z
      unfold B
      linarith
    have hy₂ : b ≤ ‖y‖ := by
      have h := norm_sub_le y z
      unfold r at hy
      linarith
    have hq := norm_pos_iff.mpr (hn _ hy₂)
    have hq' : ‖Q.eval y‖ ≤ |C| := (hC y hy₁).trans (le_abs_self _)
    have he : (121:ℝ)^k * ‖Q.eval y‖ ≤ ‖y-t‖ := by
      refine (mul_le_mul_of_nonneg_left hq' (by positivity : 0 ≤ (121:ℝ)^k)).trans ?_
      have h := norm_sub_norm_le t y
      rw [norm_sub_rev] at h
      change D ≤ _
      linarith
    rw [density,one_div,Real.le_rpow_inv_iff_of_pos (by norm_num) (norm_nonneg _)
      (Nat.cast_pos.mpr A.pos),Real.rpow_natCast,norm_div,le_div_iff₀ hq]
    exact he
  apply le_csInf (pathCosts_nonempty A.pos A.degree_top hm t z w)
  intro u hu
  simpa only [add_sub_cancel_left,mul_one] using
    crossing_cost hr (by norm_num : (0:ℝ) ≤ 121) hd hf hu

theorem inner_penalty (hm : ∀ z, (A.Q k).rootMultiplicity z < k)
    {R : ℝ} (hR : 0 < R) :
    ∀ᶠ t in cobounded ℂ, ∀ z : ℂ, ‖z‖ ≤ R → ∀ w : ℂ, ‖w‖ = ‖t‖ →
      121 ≤ distanceTo k (A.Q k) t z {w} := by
  let Q := A.Q k
  let r := R + endRadius Q 0
  let B := r+1+R
  have hr : 0 ≤ r := by unfold r; linarith [one_le_endRadius Q 0]
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) B).exists_bound_of_continuousOn
    Q.continuous.continuousOn
  let D := (121:ℝ)^k * |C|
  filter_upwards [eventually_cobounded_le_norm (B+D)] with t ht
  exact A.inner_penalty_at hm hr (fun _ hy => eval_ne_zero_outside A.monic.ne_zero hy)
    (fun y hy => hC y (by rwa [mem_closedBall,dist_zero_right])) ht

theorem ray_avoids_bounded_at (hm : ∀ z, (A.Q k).rootMultiplicity z < k)
    {R : ℝ} {t : ℂ} (hp : ∀ z : ℂ, ‖z‖ ≤ R → ∀ w : ℂ, ‖w‖ = ‖t‖ →
      121 ≤ distanceTo k (A.Q k) t z {w})
    (hu : ∀ w : ℂ, ‖w‖ = ‖t‖ → distanceTo k (A.Q k) t t {w} ≤ 120)
    (ht : R+1 ≤ ‖t‖) :
    ∀ γ : ℝ → ℂ, IsShortestRay k (A.Q k) t γ →
      ∀ s, R < ‖γ s‖ := by
  intro γ hγ s
  by_contra! hs
  have hs₀ : 0 < s := lt_of_not_ge fun h => by rw [hγ.1 _ h] at hs; linarith
  obtain ⟨b,hsb,hb⟩ := ((eventually_ge_atTop s).and
    ((hγ.escape A.pos A.degree_top A.monic hm).eventually (eventually_ge_atTop ‖t‖))).exists
  obtain ⟨u,hu',he⟩ := intermediate_value_Icc hsb (hγ.2.1.norm.continuousOn)
    (show ‖t‖ ∈ Icc ‖γ s‖ ‖γ b‖ from ⟨by linarith,hb⟩)
  have hl := hp (γ s) hs (γ u) he
  have h := hu _ he
  rw [hγ.2.2.1 s u hs₀.le hu'.1] at hl
  have he' := hγ.2.2.1 0 u le_rfl (hs₀.le.trans hu'.1)
  rw [hγ.1 0 le_rfl,sub_zero] at he'
  linarith

theorem ray_avoids_bounded (hm : ∀ z, (A.Q k).rootMultiplicity z < k)
    {R : ℝ} (hR : 0 < R) :
    ∀ᶠ t in cobounded ℂ, ∀ γ : ℝ → ℂ, IsShortestRay k (A.Q k) t γ →
      ∀ s, R < ‖γ s‖ := by
  filter_upwards [A.inner_penalty hm hR,A.circle_shortcut hm,
    eventually_cobounded_le_norm (R+1)] with t hp hu ht
  exact A.ray_avoids_bounded_at hm hp hu ht

theorem exterior_radius (hm : ∀ z, (A.Q k).rootMultiplicity z < k) :
    ∀ᶠ t in cobounded ℂ, ∀ γ : ℝ → ℂ, IsShortestRay k (A.Q k) t γ →
      ∀ s, ‖t‖ ≤ ‖γ s‖ := by
  obtain ⟨R,hR,h⟩ := A.turn_bound
  filter_upwards [A.ray_avoids_bounded hm hR] with t ht
  exact fun γ hγ => h t γ hm hγ (ht γ hγ)

end HeunSpectralTrees.Operator
