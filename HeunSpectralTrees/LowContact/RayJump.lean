module
public import HeunSpectralTrees.LowContact.CutContour
public import HeunSpectralTrees.LowContact.SmallEdge

/-! # An axis integral as the jump of two ray integrals -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Hull
open Real Set MeasureTheory Filter
open scoped Topology

variable {T S : ℂ} {R : ℝ} {f g : ℂ → ℂ}

structure Along (T : ℂ) (f : ℂ → ℂ) : Prop where
  cont : ContinuousOn f (faces T)
  diff : DifferentiableOn ℂ f (W T)
  apex : Tendsto (fun z => z*f z) (𝓝[faces T] 0) (𝓝 0)
  far : Tendsto f (distant T) (𝓝 0)
  bottom : IntegrableOn (fun t : ℝ => f t) (Ioi 0)
  axis : IntegrableOn (fun t : ℝ => f (t*T)) (Ioo 0 1)

theorem Along.truncated (hf : Along T f) (h : T.im ≠ 0) (hr : 0 < R) :
    (∫ t in (0:ℝ)..R, f t) + edge f R (T+R) =
      T*(∫ t in Ioo (0:ℝ) 1, f (t*T)) + edge f T (T+R) := by
  have hb := (moving_start hr (hf.bottom.mono_set Ioo_subset_Ioi_self)).add_const (edge f R (T+R))
  have ha := ((vertex_zero h hf.apex).add
    ((moving_start zero_lt_one hf.axis).const_mul T)).add_const (edge f T (T+R))
  rw [zero_add,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at ha
  apply tendsto_nhds_unique_of_eventuallyEq hb ha
  filter_upwards [(nhdsGT_basis_Ioc _).mem_of_mem zero_lt_one] with ε he
  exact cut_contour h hr he hf.cont hf.diff

theorem Along.limit (hf : Along T f) (h : T.im ≠ 0) :
    Tendsto (fun R : ℝ => (∫ t in (0:ℝ)..R, f t) + edge f R (T+R)) atTop
      (𝓝 (∫ t in Ioi (0:ℝ), f t)) := by
  simpa only [id_eq,add_zero] using
    (intervalIntegral_tendsto_integral_Ioi 0 hf.bottom tendsto_id).add (end_zero h hf.far)

theorem jump_integral (hf : Along T f) (hg : Along S g) (ht : T.im ≠ 0) (hs : S.im ≠ 0)
    (ha : ∀ t ∈ time, f (t*T)=g (t*S)) (hu : ∀ t : ℝ, 0 ≤ t → f (T+t)=g (S+t)) :
    (∫ t in Ioi (0:ℝ), g t) - (∫ t in Ioi (0:ℝ), f t) =
      (S-T)*(∫ t in Ioo (0:ℝ) 1, f (t*T)) := by
  have he : (∫ t in Ioo (0:ℝ) 1, f (t*T)) = ∫ t in Ioo (0:ℝ) 1, g (t*S) :=
    setIntegral_congr_fun measurableSet_Ioo fun t h => ha t (Ioo_subset_Icc_self h)
  apply tendsto_nhds_unique_of_eventuallyEq ((hg.limit hs).sub (hf.limit ht)) tendsto_const_nhds
  filter_upwards [eventually_gt_atTop 0] with R hr
  have hh : edge f T (T+R) = edge g S (S+R) := by
    apply integral_congr_ae
    filter_upwards [on_piece] with t h
    simp only [side,add_sub_cancel_left,← Complex.ofReal_mul,hu _ (mul_nonneg h.1.le hr.le)]
  rw [hf.truncated ht hr,hg.truncated hs hr,he,hh,add_sub_add_right_eq_sub,sub_mul]

end HeunSpectralTrees.LowContact.Hull
