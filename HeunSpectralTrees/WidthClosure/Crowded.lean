module

public import HeunSpectralTrees.WidthClosure.Multiplicity
public import HeunSpectralTrees.WidthClosure.Cylinder
import Mathlib.Tactic.Linarith

/-! # A small ball at a noncentral multiple collision misses every seam -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.WidthClosure
open Set Filter Topology Geometry Selection Real Metric

variable {k : ℕ} {X : ℕ → Fin (k+1) → ℂ} {Y : Fin (k+1) → ℂ} {z : ℂ}

theorem missed_ball (hk : 2 ≤ k) (hX : ∀ n, X n ∈ normalizedTies k)
    (hY : Tendsto X atTop (𝓝 Y)) (hz : z ≠ 0)
    (hm : k ≤ (rootPolynomial Y).rootMultiplicity z) :
    ∃ r > 0, ∀ᶠ n in atTop, ∀ γ, RayAt (X n,(0:ℂ)) γ → ∀ t, γ t ∉ ball z r := by
  obtain ⟨j,hj⟩ := one_exception hm
  obtain ⟨M,hM,hb⟩ := bounded_roots hY
  let δ := ‖z‖/2
  have hd : 0 < δ := half_pos (norm_pos_iff.mpr hz)
  have hz' : 2*δ ≤ ‖z‖ := by unfold δ;linarith
  let C := 1 + M/δ
  let R := ‖z‖ + δ + 4*M
  have hC : 0 < C := by unfold C; positivity
  have hR : 0 < R := by unfold R; positivity
  let ρ := δ / (4 * exp (C * R))
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hd' : ρ ≤ δ := div_le_self hd.le (by linarith [one_le_exp (mul_nonneg hC.le hR.le)])
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hb,near_roots hY hρ] with n hn he γ hr t ht
  rw [mem_ball,dist_eq_norm] at ht
  have hp : 0 < t := by
    by_contra! h
    rw [hr.1 t h,zero_sub,norm_neg] at ht
    linarith
  have ht' : t ≤ R := by
    have ha := uniform_growth hk (hX n) hr hn hM hp.le
    unfold R
    linarith [Real.add_one_le_exp t,norm_sub_norm_le (γ t) z]
  have hnear (i) (hi : i ≠ j) : ‖X n i-z‖ ≤ ρ := by simpa [hj i hi] using (he i).le
  have hg := reverse_growth hk (hX n) hr hp.le hρ hd hC hz' (ht.trans_le hd')
    (fun _ hs hg => speed_near hk (hX n) hr hs (hn j) hM hρ hnear hd hz' hg)
  have hu := exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht' hC.le)
  have hf := hg.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  have hq : ρ * (4 * exp (C*R)) = δ := div_mul_cancel₀ _ (by positivity)
  linarith [mul_lt_mul_of_pos_right ht (exp_pos (C*R))]

theorem no_total_collapse (hk : 2 ≤ k) (hX : ∀ n, X n ∈ normalizedTies k)
    (hY : Tendsto X atTop (𝓝 Y)) : ∃ j, Y j ≠ 0 := by
  by_contra! h
  obtain ⟨n,hn⟩ := (near_roots hY (show (0:ℝ) < 1/8 by norm_num)).exists
  obtain ⟨γ,hγ,_⟩ := (hX n).2.2
  have hu := uniform_growth hk (hX n) hγ
    (fun i => by simpa [h i] using (hn i).le) (by norm_num) (le_refl 0)
  rw [hγ.1 0 le_rfl,norm_zero,exp_zero] at hu
  norm_num at hu

end HeunSpectralTrees.WidthClosure
