module

public import HeunSpectralTrees.LowRadial.Paired
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-! # Dominated convergence through the two sides of an axis -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

variable {γ : ℝ → ℂ} {n p d : ℂ} {ε C : ℝ}

theorem probe_away (hn : n ≠ 0) (h : |⟪n,d⟫| ≤ C*‖d‖^2)
    (hε : 4*|ε| * C ≤ 1) (he : 0 < ε) :
    d+ε • n ≠ 0 ∧ d-ε • n ≠ 0 := by
  by_cases hd : d = 0
  · simp [hd,he.ne',hn]
  have hs := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd)
  obtain ⟨hl,hu⟩ := abs_le.mp (shifted_lower h hε hs.le)
  constructor <;> intro hz
  · have h' := norm_add_sq_real d (ε • n)
    rw [hz,norm_zero,real_inner_smul_right,real_inner_comm n d] at h'
    linarith [sq_nonneg ‖ε • n‖]
  · have h' := norm_sub_sq_real d (ε • n)
    rw [hz,norm_zero,real_inner_smul_right,real_inner_comm n d] at h'
    linarith [sq_nonneg ‖ε • n‖]

theorem pair_limit (n d : ℂ) : ContinuousAt (pairKernel n d) 0 := by
  by_cases hd : d = 0
  · rw [show pairKernel n d = fun _ => 0 by ext ε; simp [hd,pairKernel,normalKernel]]
    exact continuousAt_const
  unfold pairKernel normalKernel
  fun_prop (disch := simp [hd])

theorem small_probe (C : ℝ) : ∀ᶠ ε : ℝ in 𝓝[>] 0, 4*|ε| * C ≤ 1 := by
  have h : ContinuousAt (fun ε : ℝ => 4*|ε| * C) 0 := by fun_prop
  exact (h.continuousWithinAt (s := Ioi 0)).eventually
    (ge_mem_nhds (show 4*|(0:ℝ)| * C < 1 by simp))

theorem probe_integral (hc : ContinuousOn γ (Icc 0 1)) (hn : n ≠ 0) (hC : 0 ≤ C)
    (h : ∀ s ∈ Icc (0:ℝ) 1, |⟪n,p-γ s⟫| ≤ C*‖p-γ s‖^2) :
    Tendsto (fun ε : ℝ => ∫ s in Ioo (0:ℝ) 1, pairKernel n (p-γ s) ε)
      (𝓝[>] 0) (𝓝 (∫ s in Ioo (0:ℝ) 1, pairKernel n (p-γ s) 0)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 8*C) ?_ ?_ ?_ ?_
  · filter_upwards [small_probe C,self_mem_nhdsWithin] with ε hε he
    have hg : ContinuousOn (fun s => pairKernel n (p-γ s) ε) (Ioo 0 1) := by
      intro s hs
      have hb := Ioo_subset_Icc_self hs
      obtain ⟨hl,hr⟩ := probe_away hn (h s hb) hε he
      have ha := (hc.mono Ioo_subset_Icc_self) s hs
      unfold pairKernel normalKernel
      have hu : ContinuousWithinAt (fun s=>p-γ s) (Ioo 0 1) s :=
        continuousWithinAt_const.sub ha
      exact (Complex.continuous_re.continuousAt.comp_continuousWithinAt (continuousWithinAt_const.mul
        ((hu.add continuousWithinAt_const).inv₀ hl))).add
        (Complex.continuous_re.continuousAt.comp_continuousWithinAt (continuousWithinAt_const.mul
        ((hu.sub continuousWithinAt_const).inv₀ hr)))
    exact hg.aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [small_probe C] with ε hε
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_
    rw [Real.norm_eq_abs]
    exact bound_normal hC (h s (Ioo_subset_Icc_self hs)) hε
  · exact integrableOn_const (measure_Ioo_lt_top.ne)
  · exact Eventually.of_forall fun s => (pair_limit n (p-γ s)).continuousWithinAt.tendsto

end
end HeunSpectralTrees.LowRadial
