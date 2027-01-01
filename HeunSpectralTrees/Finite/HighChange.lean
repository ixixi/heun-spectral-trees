module

public import HeunSpectralTrees.Finite.HighSeam
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section

/-! # Changing variables along a seam -/

namespace HeunSpectralTrees.Finite.High

open Real MeasureTheory Set Filter Topology

noncomputable section

variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)} {v : Trace x j l}

theorem Sectors.strict_s (x : Sectors k) : StrictMono x.s :=
  strictMono_of_hasDerivAt_pos x.ds fun t => mul_pos (x.hs t) (x.hp t)

theorem Sectors.s_range (x : Sectors k) : range x.s = Ioi 0 := by
  apply Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    exact x.hs t
  intro s hs
  obtain ⟨a,ha⟩ := (x.sBot.eventually (gt_mem_nhds (mem_Ioi.mp hs))).exists
  obtain ⟨b,hb⟩ := (x.sTop.eventually (eventually_ge_atTop s)).exists
  exact intermediate_value_univ a b (continuous_iff_continuousAt.mpr fun t =>
    (x.ds t).continuousAt) ⟨ha.le,hb⟩

theorem Sectors.seam_substitution (x : Sectors k) (F : ℝ → ℂ) :
    (∫ s in Ioi 0, F s) = ∫ t, (↑(x.s t*x.p t):ℂ)*F (x.s t) := by
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun t _ => (x.ds t).hasDerivWithinAt) x.strict_s.injective.injOn F
  rw [image_univ,x.s_range,setIntegral_univ] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards with t
  change |x.s t*x.p t| • F (x.s t) = _
  rw [abs_of_pos (mul_pos (x.hs t) (x.hp t)),Complex.real_smul]

theorem Transported.lineIntegral_eq (u : Transported v)
    (a : ℝ → ℝ) (f : ℂ) (F : ℝ → ℂ)
    (h : ∀ t, u.G t (2*π*a t) = (↑(exp t):ℂ)*f*F (x.s t)) :
    u.lineIntegral a = f*∫ s in Ioi 0, F s := by
  rw [x.seam_substitution,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have ht : (↑(exp (-t)):ℂ) * exp t = 1 := by
    rw [← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero,Complex.ofReal_one]
  rw [line,turnValue,h,Sectors.rate,Sectors.raw]
  simp only [Complex.ofReal_mul]
  linear_combination ↑(x.s t)*↑(x.p t)*f*F (x.s t)*ht

end
end HeunSpectralTrees.Finite.High
