module

public import HeunSpectralTrees.Selection.SectorBoundary
public import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.Linarith

/-!
# All points of a straight diameter are approached from one side
-/

@[expose] public section

open Polynomial Filter Topology Metric Set Complex
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

theorem diameter_in_component_closure {D : Set ℂ} {r : ℝ} {G : ℂ → ℂ} {y z w : ℂ}
    (hG : ContinuousOn G (ball 0 r))
    (hD : ∀ x ∈ ball (0:ℂ) r, x.im ≠ 0 → G x ∈ D)
    (hy : y ∈ ball (0:ℂ) r) (hyi : y.im ≠ 0) (hyw : G y ∈ connectedComponentIn D w)
    (hz : z ∈ ball (0:ℂ) r) (hzi : z.im = 0) :
    G z ∈ closure (connectedComponentIn D w) := by
  let f := fun s : ℝ ↦ (1-s) • z + s • y
  have hf : Continuous f := by unfold f; fun_prop
  have hb : MapsTo f (Ioc (0:ℝ) 1) (ball 0 r) := by
    intro s hs
    exact (convex_ball _ _) hz hy (sub_nonneg.mpr hs.2) hs.1.le (sub_add_cancel _ _)
  have hi : (G ∘ f) '' Ioc (0:ℝ) 1 ⊆ D := by
    rintro _ ⟨s,hs,rfl⟩
    apply hD _ (hb hs)
    simp only [f,add_im,smul_im,smul_eq_mul,hzi,mul_zero,zero_add]
    exact mul_ne_zero hs.1.ne' hyi
  have hconn := isPreconnected_Ioc.image (G ∘ f) (hG.comp hf.continuousOn hb)
  have hy' : G y ∈ (G ∘ f) '' Ioc (0:ℝ) 1 := ⟨1,⟨zero_lt_one,le_rfl⟩,by simp [f]⟩
  have ht : Tendsto (G ∘ f) (𝓝[>] 0) (𝓝 (G z)) := by
    have hf₀ : Tendsto f (𝓝[>] 0) (𝓝 z) := by
      simpa [f] using (hf.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
    exact ((hG z hz).continuousAt (isOpen_ball.mem_nhds hz)).tendsto.comp hf₀
  rw [connectedComponentIn_eq hyw]
  apply mem_closure_of_tendsto ht
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  exact hconn.subset_connectedComponentIn hy' hi (mem_image_of_mem _ hs)

end HeunSpectralTrees.Selection
