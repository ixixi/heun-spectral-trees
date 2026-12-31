module

public import HeunSpectralTrees.Geometry.InnerPrimitive
public import HeunSpectralTrees.Geometry.SegmentImage
public import HeunSpectralTrees.Geometry.SegmentMeeting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The inner distance is the modulus of a primitive -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m : ℕ} {z : ℂ} {γ : ℝ → ℂ} {F : ℂ → ℂ}

theorem nonreal_mem_innerSlit (hz : z.im ≠ 0) : z ∈ innerSlit :=
  Or.inr (by simpa using hz)

theorem inner_distance_developed (hk : 0 < k) (hm : m < k)
    (hF : ∀ z ∈ innerSlit, HasDerivAt F (innerForm k m z) z)
    (h₀ : Tendsto F (𝓝[innerSlit] 1) (𝓝 0)) (hz : z.im ≠ 0) :
    innerDistance k m 1 z = ‖F z‖ := by
  let D := innerDistance k m 1 z
  have hD : 0 < D := plane_distanceTo_pos hk (pow_ne_zero _ X_ne_zero)
    (inner_multiplicity hm) 1 (fun h : z = 1 => hz (by rw [h,Complex.one_im]))
  obtain ⟨γ,hγ,he⟩ := inner_geodesic_between hk hm z (show D = _ from rfl)
  have h₁ (s) (hs : s ∈ Ioo 0 D) : γ s ∈ innerSlit :=
    nonreal_mem_innerSlit (inner_segment_nonreal hk hm hγ (by rwa [he]) hs)
  have h₂ : Tendsto γ (𝓝[>] 0) (𝓝[innerSlit] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h := (hγ.2.1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [hγ.1] at h
    · filter_upwards [Ioo_mem_nhdsGT hD] with s hs using h₁ s hs
  have hc : ContinuousAt (F ∘ γ) D :=
    (hF _ (show γ D ∈ innerSlit from he.symm ▸ nonreal_mem_innerSlit hz)).continuousAt.comp
      hγ.2.1.continuousAt
  have h₃ : ‖(F ∘ γ) D‖ = D := by
    apply segment_image hD (h₀.comp h₂) hc
    intro s hs
    apply hγ.local_line hk (pow_ne_zero _ X_ne_zero) (inner_multiplicity hm) hs
    filter_upwards [open_innerSlit.mem_nhds (h₁ s hs)] with u hu using innerForm_flat hk hF hu
  rw [Function.comp_apply,he] at h₃
  exact h₃.symm

end HeunSpectralTrees.Geometry
