module

public import HeunSpectralTrees.Velocity.BranchEnd
public import HeunSpectralTrees.Velocity.Uniform

@[expose] public section

/-! # The two real components of the periodic displacement -/

namespace HeunSpectralTrees.Velocity
open Complex Real Set Filter Topology Finite.High MeasureTheory
noncomputable section
variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)} {v : Trace x j l}
variable {u : Transported v} (a : Branch u)

theorem disp_periodic (h : u.End atBot 1) (t : ℝ) :
    Function.Periodic (disp a t) (2*π) := by
  obtain ⟨_,hK⟩ := end_chart a (Or.inr rfl) h one_ne_zero
  obtain ⟨s,hs⟩ := hK.exists
  have h₀ := (hs 0 (left_mem_Icc.mpr zero_le_one)).1
  have h₁ := (hs 1 (right_mem_Icc.mpr zero_le_one)).1
  rw [mul_zero] at h₀
  rw [mul_one,← zero_add (2*π),unwound_periodic,zero_add] at h₁
  exact disp_periodic_of_eq a (neg_injective (sub_left_inj.mp (h₁.trans h₀.symm))) t

theorem disp_regular_re (h : u.End atBot 1) :
    Regular (fun t y => (disp a t y).re) (fun t y => (angleRate u t y).re)
      (fun t y => (timeRate u t y).re) := by
  constructor
  · intro t y
    exact congrArg Complex.re (disp_periodic a h t y)
  · intro t
    obtain ⟨_,hl⟩ := disp_lipschitz a t
    exact ⟨_,reCLM.lipschitzWith.comp hl⟩
  · intro t
    filter_upwards [disp_dθ a t,disp_dt a t,angleRate_cont a t] with w h₁ h₂ h₃
    exact ⟨dre h₁,dre h₂,continuous_re.continuousAt.comp h₃⟩
  · intro t
    obtain ⟨B,hB,hb⟩ := time_bound a t
    refine ⟨B,hB,?_⟩
    filter_upwards [hb] with s hs w hw
    obtain ⟨h₁,h₂⟩ := hs w hw
    rw [← sub_re]
    exact ⟨(abs_re_le_norm _).trans h₁,(abs_re_le_norm _).trans h₂⟩

theorem disp_regular_im (h : u.End atBot 1) :
    Regular (fun t y => (disp a t y).im) (fun t y => (angleRate u t y).im)
      (fun t y => (timeRate u t y).im) := by
  constructor
  · intro t y
    exact congrArg Complex.im (disp_periodic a h t y)
  · intro t
    obtain ⟨_,hl⟩ := disp_lipschitz a t
    exact ⟨_,imCLM.lipschitzWith.comp hl⟩
  · intro t
    filter_upwards [disp_dθ a t,disp_dt a t,angleRate_cont a t] with w h₁ h₂ h₃
    exact ⟨dimag h₁,dimag h₂,continuous_im.continuousAt.comp h₃⟩
  · intro t
    obtain ⟨B,hB,hb⟩ := time_bound a t
    refine ⟨B,hB,?_⟩
    filter_upwards [hb] with s hs w hw
    obtain ⟨h₁,h₂⟩ := hs w hw
    rw [← sub_im]
    exact ⟨(abs_im_le_norm _).trans h₁,(abs_im_le_norm _).trans h₂⟩

end
end HeunSpectralTrees.Velocity
