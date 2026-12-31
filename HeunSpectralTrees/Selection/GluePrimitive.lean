module

public import HeunSpectralTrees.Selection.GluePole
public import HeunSpectralTrees.Selection.GlueFubini
public import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Primitives in a plane domain with no bounded complementary components
-/

@[expose] public section

open Filter Topology Set Metric MeasureTheory

namespace HeunSpectralTrees.Selection

variable {x y : ℂ} {f : ℂ → ℂ} {U : Set ℂ}

theorem segment_increment (hf : AnalyticOnNhd ℂ f U)
    (hs : segment ℝ x y ⊆ U) : contourIncrement U f x y (segmentStep x y f) :=
  ⟨_,hs,arcLine_compact x y,left_mem_segment ℝ x y,right_mem_segment ℝ x y,
    segmentPole x y,segmentPole_tendsto x y,fun _ hz ↦ segmentPole_derivative hz,
    fun _ hc hp he ↦ segmentPole_test (hf.mono hs) hc hp he⟩

theorem increment_exists (hu : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (hx : x ∈ U) (hy : y ∈ connectedComponentIn U x) :
    ∃ a, contourIncrement U f x y a := by
  let S := {z | ∃ a, contourIncrement U f x z a}
  have hstep {u v : ℂ} (h : u ∈ S) (hs : segment ℝ u v ⊆ U) : v ∈ S := by
    obtain ⟨a,ha⟩ := h
    exact ⟨_,ha.trans hf (segment_increment hf hs)⟩
  have ho : IsOpen S := by
    apply Metric.isOpen_iff.mpr
    intro z hz
    have hz' : z ∈ U := by
      obtain ⟨_,K,hK,_,_,hz',_⟩ := hz
      exact hK hz'
    obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp hu _ hz'
    exact ⟨r,hr,fun u h ↦ hstep hz
      (((convex_ball _ _).segment_subset (mem_ball_self hr) h).trans hb)⟩
  have hx' : x ∈ S := by
    refine ⟨_,segment_increment hf ?_⟩
    simpa using hx
  have hc : connectedComponentIn U x ⊆ S := by
    apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset ho
      ⟨x,mem_connectedComponentIn hx,hx'⟩
    rintro z ⟨hz,hzu⟩
    obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp hu _ (connectedComponentIn_subset _ _ hzu)
    obtain ⟨w,hw,hws⟩ := mem_closure_iff_nhds.mp hz _ (ball_mem_nhds _ hr)
    exact hstep hws (((convex_ball _ _).segment_subset hw (mem_ball_self hr)).trans hb)
  exact hc hy

theorem primitive_on_component (hu : IsOpen U) (hn : NoHoles U)
    (hf : AnalyticOnNhd ℂ f U) (hx : x ∈ U) : Complex.IsExactOn f (connectedComponentIn U x) := by
  classical
  let P := fun z ↦ if h : z ∈ connectedComponentIn U x then
    (increment_exists hu hf hx h).choose else 0
  have hp (z) (hz : z ∈ connectedComponentIn U x) : contourIncrement U f x z (P z) := by
    rw [show P z = _ from dite_eq_left hz]
    exact (increment_exists hu hf hx hz).choose_spec
  refine ⟨P,?_⟩
  intro z hz
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp hu.connectedComponentIn z hz
  have hb' := hb.trans (connectedComponentIn_subset _ _)
  have hd : DifferentiableOn ℂ f (ball z r) :=
    fun _ h ↦ (hf _ (hb' h)).differentiableAt.differentiableWithinAt
  obtain ⟨g,h₀,hg⟩ := hd.isExactOn_ball.with_val_at z (P z)
  apply (hg z (mem_ball_self hr)).congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds z hr] with w hw
  have hs := (convex_ball z r).segment_subset (mem_ball_self hr) hw
  have h := (hp w (hb hw)).unique hu hn hf ((hp z hz).trans hf
    (segment_increment hf (hs.trans hb')))
  have he := arcLine_fundamental (x := z) (y := w) (g := g) (g' := f)
    (fun u h ↦ hg u (hs h)) (hd.continuousOn.mono hs)
  rw [he,h₀,add_sub_cancel] at h
  exact h

theorem primitive_no_holes (hu : IsOpen U) (hn : NoHoles U)
    (hf : AnalyticOnNhd ℂ f U) : Complex.IsExactOn f U := by
  classical
  let C := fun z ↦ connectedComponentIn U z
  let P := fun S ↦ if h : Complex.IsExactOn f S then h.choose else fun _ ↦ 0
  refine ⟨fun z ↦ P (C z) z,?_⟩
  intro z hz
  have h : Complex.IsExactOn f (C z) := primitive_on_component hu hn hf hz
  have hd : HasDerivAt (P (C z)) (f z) z := by
    rw [show P (C z) = _ from dite_eq_left h]
    exact h.choose_spec z (mem_connectedComponentIn hz)
  apply hd.congr_of_eventuallyEq
  filter_upwards [hu.connectedComponentIn.mem_nhds (mem_connectedComponentIn hz)] with y hy
  unfold C
  rw [connectedComponentIn_eq hy]

end HeunSpectralTrees.Selection
