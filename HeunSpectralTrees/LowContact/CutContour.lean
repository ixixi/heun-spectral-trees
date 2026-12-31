module
public import HeunSpectralTrees.LowContact.OpenSides
public import HeunSpectralTrees.LowContact.ScaleEdge

/-! # The contour with a slit at the vertex -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Hull
open Real Set MeasureTheory Filter
open scoped Topology

variable {T : ℂ} {R ε : ℝ} {f : ℂ → ℂ}

theorem ground_inside (h : T.im ≠ 0) (hr : 0 < R) : (R:ℂ) ∈ faces T := by
  simpa [grid] using faces_grid h hr.le (left_mem_Icc.mpr zero_le_one) (by simpa using hr)

theorem axis_inside (h : T.im ≠ 0) (he : ε ∈ Ioc (0:ℝ) 1) : (ε:ℂ)*T ∈ faces T := by
  simpa [grid] using faces_grid h (r := 0) le_rfl (show ε ∈ time from ⟨he.1.le,he.2⟩) (by simpa using he.1)

theorem cut_contour (h : T.im ≠ 0) (hr : 0 < R) (he : ε ∈ Ioc (0:ℝ) 1)
    (hc : ContinuousOn f (faces T)) (hd : DifferentiableOn ℂ f (W T)) :
    (∫ t in ε..R, f t) + edge f R (T+R) =
      edge f ε (ε*T) + T*(∫ t in ε..1, f (t*T)) + edge f T (T+R) := by
  have hh := convex_faces h
  have hi : DifferentiableOn ℂ f (interior (faces T)) := by rwa [faces_interior h]
  obtain ⟨w,hw⟩ := W_nonempty h
  have hw' : w ∈ interior (faces T) := by rwa [faces_interior h]
  obtain ⟨F,hF⟩ := primitive hh hi
  have ht : T+R ∈ faces T := by
    simpa [grid,add_comm] using faces_grid h hr.le (right_mem_Icc.mpr zero_le_one)
      (add_pos hr zero_lt_one)
  have h₁ : T ∈ faces T := by simpa using axis_inside h (right_mem_Ioc.mpr zero_lt_one)
  have a := ground_inside h he.1
  have b := ground_inside h hr
  have c := axis_inside h he
  have hx := edge_regular hh hw' a b hi hc hF
  have hy := edge_regular hh hw' b ht hi hc hF
  have hu := edge_regular hh hw' a c hi hc hF
  have hv := edge_regular hh hw' c h₁ hi hc hF
  have hw₁ := edge_regular hh hw' h₁ ht hi hc hF
  have e := (hx.add hy).eq ((hu.add hv).add hw₁)
  have q := scaled_edge f T ε 1
  rw [Complex.ofReal_one,one_mul] at q
  rwa [edge_ground,q] at e

end HeunSpectralTrees.LowContact.Hull
