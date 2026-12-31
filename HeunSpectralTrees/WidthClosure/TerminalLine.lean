module

public import HeunSpectralTrees.WidthClosure.LateInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A collision at the mark would put all terminal coefficients on a real line -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.WidthClosure
open Set Filter Topology Geometry Selection Metric Complex

variable {k : ℕ} {X : ℕ → Fin (k+1) → ℂ} {Y : Fin (k+1) → ℂ}
    {j : Fin (k+1)} {G : ℕ → ℝ → ℂ} {b : ℂ}

theorem unit_limit (hk : 2 ≤ k) (hX : ∀ n, X n ∈ normalizedTies k)
    (hr : ∀ n, RayAt (X n,(0:ℂ)) (G n))
    (hb : Tendsto (fun n => terminalCoefficient (G n)) atTop (𝓝 b)) :
    ‖b‖ = 1 := tendsto_nhds_unique_of_eventuallyEq hb.norm tendsto_const_nhds
      (Eventually.of_forall fun n => terminal_unit hk (hX n) (hr n))

theorem terminal_real (hk : 2 ≤ k) (hX : ∀ n, X n ∈ normalizedTies k)
    (hY : Tendsto X atTop (𝓝 Y)) (hj : ∀ i, i ≠ j → Y i = 0) (hn : Y j ≠ 0)
    (hr : ∀ n, RayAt (X n,(0:ℂ)) (G n))
    (hb : Tendsto (fun n => terminalCoefficient (G n)) atTop (𝓝 b)) :
    (b⁻¹*Y j).im = 0 := by
  have hbn : b ≠ 0 := norm_ne_zero_iff.mp ((unit_limit hk hX hr hb).trans_ne one_ne_zero)
  by_contra hh
  let p : Marked k := (Y,0)
  let Z (n : ℕ) : Marked k := (X n,0)
  have hZ : Tendsto Z atTop (𝓝 p) := hY.prodMk_nhds tendsto_const_nhds
  obtain ⟨P,W,r,ρ,h₁,_,h₀,hP,hE⟩ := end_patch p
  have ha : ∀ᶠ y in 𝓝 ((0:ℂ)), AnalyticAt ℂ P (p,y) ∧
      ((b⁻¹/Complex.exp (P (p,y))) * Y j).im ≠ 0 := by
    have ht := (tendsto_const_nhds (x := p)).prodMk_nhds (show Tendsto (fun z : ℂ => z) (𝓝 0) (𝓝 0) from tendsto_id)
    have hc := hP.self_of_nhds.1.continuousAt.tendsto.comp ht
    refine (ht.eventually hP).and ?_ |>.mono fun _ h => ⟨h.1.1,h.2⟩
    have he := Complex.continuous_im.continuousAt.tendsto.comp
      (((tendsto_const_nhds (x := b⁻¹)).div hc.cexp (Complex.exp_ne_zero _)).mul_const (Y j))
    exact he.eventually (eventually_ne_nhds (by simpa [h₀] using hh))
  obtain ⟨d,hd,hd'⟩ := Metric.eventually_nhds_iff_ball.mp ha
  let a := min r (d/2)
  have hpa : 0 < a := lt_min h₁ (half_pos hd)
  obtain ⟨R,hR,hT⟩ := tail_bound hk hX hY hr hpa
  let s := R+1
  have hs : R < s := lt_add_one R
  obtain ⟨u,hu,φ,hφ,hl,hu'⟩ := real_limit hk hX hY hj hn hr (hR.trans hs)
    (r := a) (hT.mono fun n h => ⟨(h s hs).1,ball_subset_closedBall (h s hs).2⟩)
  have hm : u ∈ ball (0:ℂ) d := (closedBall_subset_ball (lt_of_le_of_lt
    (min_le_right r (d/2)) (half_lt_self hd))) hu
  obtain ⟨hA,hU⟩ := hd' u hm
  have ht := (hZ.comp hφ.tendsto_atTop).prodMk_nhds hl
  have hc := (hl.mul (hA.continuousAt.tendsto.comp ht).cexp).const_mul (Real.exp s : ℂ)
  have he : (Real.exp s:ℂ)*(u*Complex.exp (P (p,u))) = b⁻¹ := by
    apply tendsto_nhds_unique_of_eventuallyEq hc ((hb.inv₀ hbn).comp hφ.tendsto_atTop)
    filter_upwards [hφ.tendsto_atTop.eventually (hZ.eventually hE),
      hφ.tendsto_atTop.eventually hT] with n hp h
    refine hp.ray_terminal h₁ (by omega) (natDegree_rootPolynomial _)
      (monic_rootPolynomial _) (regular hk (hX _)) (hr _) hR ?_ hs
    intro t ht'
    obtain ⟨hn',hb'⟩ := h t ht'
    exact ⟨norm_pos_iff.mp (zero_lt_one.trans hn'),
      ball_subset_ball (min_le_left r _) hb'⟩
  apply hU
  rw [← he,← mul_assoc,mul_div_cancel_right₀ _ (Complex.exp_ne_zero _),
    mul_assoc,Complex.mul_im,hu',Complex.ofReal_im,mul_zero,zero_mul,add_zero]

end HeunSpectralTrees.WidthClosure
