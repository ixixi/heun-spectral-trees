module

public import HeunSpectralTrees.Finite.HighWeights

@[expose] public section

/-! # Convolution of a sector weight and comparison of terminal masses -/

namespace HeunSpectralTrees.Finite.High.Sectors

open MeasureTheory Filter Topology Set

noncomputable section

variable {k : ℕ} (x : Sectors k) (j : Fin (k+1))

def convolution (t : ℝ) := ∫ v in Iic t, Real.exp (v-t)*x.weight j v

theorem weight_pos (t : ℝ) : 0 < x.weight j t :=
  div_pos (x.density_pos j t) (x.m_pos j)

theorem weight_cont : Continuous (x.weight j) := (x.density_cont j).div_const _

theorem tail_ge (t : ℝ) : 0 ≤ x.tail j t :=
  setIntegral_nonneg measurableSet_Ioi (fun t _ => (x.weight_pos j t).le)

theorem tail_le (t : ℝ) : x.tail j t ≤ x.mass.R t := by
  rcases le_total (x.A j t) (x.m j) with ha|ha
  · refine integral_mono_ae (x.weight_int j).integrableOn x.mass.integrable_h.integrableOn ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact (div_le_iff₀ (x.m_pos j)).mpr
      (mul_le_mul_of_nonneg_left (((x.decreasing j) hy).le.trans ha) (x.mass.hh y).le)
  · have hc := intervalIntegral.integral_Iic_add_Ioi
      ((x.weight_int j).integrableOn (s := Iic t)) (x.weight_int j).integrableOn
    have hle : (k:ℝ)+1-x.mass.R t ≤ ∫ y in Iic t, x.weight j y := by
      unfold weight
      rw [integral_div,le_div_iff₀ (x.m_pos j),mul_comm]
      exact (mul_le_mul_of_nonneg_right (ha.trans (x.A_lt_u j t).le)
        ((x.H_pos t).le.trans (x.H_below_mass t))).trans (x.cumulative_lower j t)
    rw [x.weight_mass] at hc
    unfold tail
    linarith only [hc,hle]

theorem weighted_bounds {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) (t : ℝ) :
    0 ≤ x.weightedTail j w t ∧ x.weightedTail j w t ≤ x.mass.R t :=
  ⟨mul_nonneg hw (x.tail_ge j t),
    (mul_le_of_le_one_left (x.tail_ge j t) hw').trans (x.tail_le j t)⟩

theorem conv_integrable (t : ℝ) :
    IntegrableOn (fun v => Real.exp (v-t)*x.weight j v) (Iic t) := by
  have hc := x.weight_cont j
  have hcont : Continuous (fun v => Real.exp (v-t)*x.weight j v) := by fun_prop
  refine (x.weight_int j).integrableOn.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with v hv
  rw [Real.norm_of_nonneg (mul_pos (Real.exp_pos _) (x.weight_pos j v)).le]
  exact mul_le_of_le_one_left (x.weight_pos j v).le
    (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hv))

theorem convolution_eq (t : ℝ) : x.convolution j t = x.H t*x.u j t/x.m j := by
  let a := x.factor*Real.exp (-t)/x.m j
  have hd : ∀ v, HasDerivAt (fun y => a*x.ρ j y) (Real.exp (v-t)*x.weight j v) v := by
    intro v
    have h : HasDerivAt (x.ρ j) (x.A j v*(x.s v*x.p v)) v := x.dρ j v
    convert h.const_mul a using 1
    change Real.exp (v-t)*(x.p v*(x.factor*(x.s v*Real.exp (-v)))*x.A j v/x.m j) = _
    rw [Real.exp_sub,Real.exp_neg]
    unfold a
    rw [Real.exp_neg]
    have := Real.exp_pos t
    have := Real.exp_pos v
    have := x.m_pos j
    field_simp
  have ht : Tendsto (fun v => a*x.ρ j v) atBot (𝓝 0) := by
    simpa using (x.ρBot j).const_mul a
  rw [convolution,integral_Iic_of_hasDerivAt_of_tendsto' (fun v _ => hd v)
    (x.conv_integrable j t) ht]
  unfold H raw u a
  have := x.hs t
  field_simp
  ring

theorem convolution_bound (t : ℝ) : x.convolution j t ≤ (x.mass.profile t).D := by
  let d := x.mass.R t/((k:ℝ)+1)
  have hd : 0 ≤ d := div_nonneg (x.mass.hR t).le (by positivity)
  have he : (x.mass.profile t).D = x.H t+d := by
    change x.H t+x.mass.R t*(1/((k:ℝ)+1)) = _
    rw [← mul_div_assoc,mul_one]
  have hH : x.H t ≤ 1-d := x.H_below t
  have h₁ : x.H t ≤ (x.H t+d)*(1-d) := by
    linarith only [mul_nonneg hd (sub_nonneg.mpr hH)]
  rw [x.convolution_eq,div_le_iff₀ (x.m_pos j),he]
  calc
    _ ≤ (x.H t+d)*(1-d)*x.u j t := mul_le_mul_of_nonneg_right h₁ (x.u_pos j t).le
    _ = (x.H t+d)*(x.u j t*(1-d)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (x.mass_lower j t) (add_nonneg (x.H_pos t).le hd)

end
end HeunSpectralTrees.Finite.High.Sectors
