module

public import HeunSpectralTrees.Selection.GlueZero
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# A convex model for strict sublevels near ordinary points, seams and the apex
-/

@[expose] public section

open Filter Topology Set Metric

namespace HeunSpectralTrees.Selection

variable {U V W : Set ℂ} {F g : ℂ → ℂ} {x y c : ℂ} {r : ℝ}

theorem OneLowerSide.of_chart (hv : Convex ℝ V) (hy : y ∈ closure V)
    (hg : Tendsto g (𝓝[V] y) (𝓝 x)) (hf : Tendsto F (𝓝[U] x) (𝓝 y))
    (he : ∀ᶠ z in 𝓝[U] x, g (F z) = z ∧ F z ∈ V)
    (hi : ∀ᶠ w in 𝓝[V] y, g w ∈ U ∧ ContinuousWithinAt g V w) :
    OneLowerSide U x := by
  have : (𝓝[V] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy
  refine ⟨mem_closure_of_tendsto hg (hi.mono fun _ hw ↦ hw.1),?_⟩
  obtain ⟨s,hs,hb⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hi)
  let T := ball y s ∩ V
  have hc : ContinuousOn g T := fun w hw ↦ (hb _ hw.1 hw.2).2.mono inter_subset_right
  refine ⟨g '' T,?_,((convex_ball _ _).inter hv).isPreconnected.image _ hc,?_⟩
  · change ∀ᶠ z in 𝓝[U] x, z ∈ g '' T
    filter_upwards [he,hf.eventually (ball_mem_nhds y hs)] with z hz hz'
    exact ⟨F z,⟨hz',hz.2⟩,hz.1⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact (hb _ hw.1 hw.2).1

theorem closure_convex_slice (hw : Convex ℝ W) (ho : IsOpen W) (hc : c ∈ W)
    (hy : y ∈ closure W) (hr : 0 < r) (hd : dist y c ≤ r) :
    y ∈ closure (W ∩ ball c r) := by
  let p := fun s : ℝ ↦ (1-s) • y + s • c
  have ht : Tendsto p (𝓝[>] 0) (𝓝 y) := by
    have hp : Continuous p := by unfold p; fun_prop
    simpa [p] using hp.continuousAt (x := 0) |>.continuousWithinAt (s := Ioi 0) |>.tendsto
  apply mem_closure_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  have hx : p s ∈ openSegment ℝ y c :=
    ⟨1-s,s,sub_pos.mpr hs.2,hs.1,sub_add_cancel _ _,rfl⟩
  have h₁ := hw.openSegment_closure_interior_subset_interior hy (show c ∈ interior W from ho.interior_eq.symm ▸ hc)
  have h₂ := (convex_ball c r).openSegment_closure_interior_subset_interior
    (show y ∈ closure (ball c r) by rw [closure_ball c hr.ne']; exact hd)
    (by rw [isOpen_ball.interior_eq]; exact mem_ball_self hr)
  exact ⟨interior_subset (h₁ hx),interior_subset (h₂ hx)⟩

end HeunSpectralTrees.Selection

