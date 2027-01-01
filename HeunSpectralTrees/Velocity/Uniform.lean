module

public import HeunSpectralTrees.Velocity.Segment
public import HeunSpectralTrees.Velocity.Branch

@[expose] public section

/-! # Logarithmic increments on a circle and on a compact time interval -/

namespace HeunSpectralTrees.Velocity
open Complex Real Set Filter Topology Finite.High MeasureTheory
noncomputable section

variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)} {v : Trace x j l}
variable {u : Transported v} (a : Branch u)

include a in
theorem circle_min (t : ℝ) : ∃ m > (0:ℝ), ∀ y, m ≤ ‖u.G t y‖ := by
  obtain ⟨y,_,hy⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by positivity : (0:ℝ) ≤ 2*π)) (u.cont t).norm.continuousOn
  refine ⟨_,norm_pos_iff.mpr (field_ne a t y),?_⟩
  intro w
  obtain ⟨z,hz,e⟩ := (u.periodic t).exists_mem_Ico (by positivity) w 0
  rw [zero_add] at hz
  rw [e]
  exact hy (Ico_subset_Icc_self hz)

theorem circle_lipschitz (u : Transported v) (t : ℝ) : ∃ K, LipschitzWith K (u.G t) := by
  obtain ⟨K,hK⟩ := u.re.lipschitz t
  obtain ⟨L,hL⟩ := u.im.lipschitz t
  refine ⟨K+L,LipschitzWith.of_dist_le_mul fun y z => ?_⟩
  rw [dist_eq_norm,NNReal.coe_add,add_mul]
  apply (norm_le_abs_re_add_abs_im _).trans
  rw [sub_re,sub_im]
  exact add_le_add (by simpa only [Real.dist_eq] using hK.dist_le_mul y z)
    (by simpa only [Real.dist_eq] using hL.dist_le_mul y z)

theorem disp_lipschitz (t : ℝ) : ∃ K, LipschitzWith K (disp a t) := by
  obtain ⟨m,hm,hn⟩ := circle_min a t
  have hc : Continuous (a.W t) := a.continuous.comp (continuous_const.prodMk continuous_id')
  obtain ⟨K,hK⟩ := lift_lipschitz hm hn (circle_lipschitz u t) hc (a.eq t)
  refine ⟨K+1,LipschitzWith.of_dist_le_mul fun y z => ?_⟩
  have hl := hK.dist_le_mul y z
  rw [dist_eq_norm] at hl
  rw [dist_eq_norm,NNReal.coe_add,NNReal.coe_one,add_mul,one_mul]
  unfold disp
  rw [sub_sub_sub_comm,neg_sub_neg,← sub_mul,← ofReal_sub]
  apply (norm_sub_le _ _).trans
  rw [norm_sub_rev,norm_mul,norm_I,norm_real,mul_one,← dist_eq_norm y z]
  exact add_le_add hl le_rfl

theorem time_bound (t : ℝ) : ∃ B ≥ (0:ℝ), ∀ᶠ s in 𝓝 t, ∀ w ∈ Ioc (0:ℝ) 1,
    ‖angleRate u s (2*π*w)‖ ≤ B ∧ ‖disp a s (2*π*w)-disp a t (2*π*w)‖ ≤ B*|s-t| := by
  obtain ⟨m,hm,hn⟩ := circle_min a t
  obtain ⟨L,hL,hg⟩ := u.delta_bound t
  obtain ⟨A,hA,ha⟩ := u.re.loc t
  obtain ⟨D,hD,hd⟩ := u.im.loc t
  obtain ⟨r,hr,hr'⟩ := radius hL hm
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp hg
  let R := min r δ
  have hR : 0 < R := lt_min hr hδ
  have hR' : L*R ≤ m/2 := (mul_le_mul_of_nonneg_left (min_le_left _ _) hL).trans hr'
  refine ⟨max ((A+D)/(m/2)+1) (3/2*(L/m)),by positivity,?_⟩
  filter_upwards [ha,hd,Metric.ball_mem_nhds t hR] with s hs hs' hst w hw
  rw [Metric.mem_ball,Real.dist_eq] at hst
  have hG (z : ℝ) (hz : |z-t| < R) :
      ‖u.G z (2*π*w)-u.G t (2*π*w)‖ ≤ L*|z-t| :=
    hδ' (show dist z t < δ by rw [Real.dist_eq]; exact hz.trans_le (min_le_right _ _)) w hw
  constructor
  · have hm' : m/2 ≤ ‖u.G s (2*π*w)‖ := by
      have h := (hG s hst).trans ((mul_le_mul_of_nonneg_left hst.le hL).trans hR')
      rw [norm_sub_rev] at h
      linarith only [hn (2*π*w),h,norm_le_norm_sub_add (u.G t (2*π*w)) (u.G s (2*π*w))]
    apply le_trans _ (le_max_left _ _)
    unfold angleRate
    apply (norm_sub_le _ _).trans
    rw [norm_neg,norm_div,norm_I]
    refine add_le_add ?_ le_rfl
    exact (div_le_div_of_nonneg_right ((norm_le_abs_re_add_abs_im _).trans
      (add_le_add (hs w hw).1 (hs' w hw).1)) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hm')
  · have hc : Continuous (fun z => u.G z (2*π*w)) :=
      u.continuous.comp (continuous_id'.prodMk continuous_const)
    have hc' : Continuous (fun z => a.W z (2*π*w)) :=
      a.continuous.comp (continuous_id'.prodMk continuous_const)
    unfold disp
    rw [sub_sub_sub_cancel_right,neg_sub_neg,norm_sub_rev]
    exact (short_log hc hc' (fun z => a.eq z _) hm (hn _) hL hR hG hR' hst).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

end
end HeunSpectralTrees.Velocity
