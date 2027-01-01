module

public import HeunSpectralTrees.Spatial.CoreBound

@[expose] public section

/-! # Comparison between the spatial integral and both scalar bounds -/

namespace HeunSpectralTrees.Spatial

open HeunSpectralTrees.Finite.High
open MeasureTheory

noncomputable section

variable {k : ℕ}

def denominator (x : Sectors k) (r : Fin 6) (t : ℝ) :=
  spatialDenom (x.mass.R t) (x.mass.profile t).ρ ((constants r).d/1000) (x.mass.profile t).G

theorem row_limits (r : Fin 6) : 0 ≤ ((constants r).d:ℝ)/1000 ∧
    ((constants r).d:ℝ)/1000 ≤ 2 := by
  obtain ⟨r,hr⟩ := r
  interval_cases r <;> norm_num [constants]

theorem denominator_lower (x : Sectors k) (r : Fin 6) (t : ℝ) :
    B ≤ denominator x r t := by
  have hρ : (x.mass.profile t).ρ ≤ 1 := (x.mass.profile t).hhi
  have hG := (x.mass.profile t).hG
  have h₁ := mul_nonneg (row_limits r).1 hG.le
  have h₂ := mul_nonneg (show 0 ≤ J*(x.mass.R t)^2 by unfold J; positivity)
    (show 0 ≤ 1-(x.mass.profile t).ρ/2 by linarith)
  unfold denominator spatialDenom
  linarith

theorem denominator_pos (x : Sectors k) (r : Fin 6) (t : ℝ) :
    0 < denominator x r t :=
  lt_of_lt_of_le (by unfold B; norm_num) (denominator_lower x r t)

theorem core_density (x : Sectors k) (a b : Choice k) (r : Fin 6)
    {A : ℝ} (ha : 0 ≤ A) (t : ℝ) :
    core A (a.amount x t) (b.amount x t)/denominator x r t ≤
      majorWeight x.mass ((constants r).d/2000) t * core A (a.factor x t) (b.factor x t) := by
  have h₁ := density_bound (x.mass.profile t) (row_limits r).1 (row_limits r).2
  rw [show ((constants r).d:ℝ)/1000/2 = (constants r).d/2000 by ring] at h₁
  change x.mass.h t / denominator x r t ≤ density k _ (x.mass.R t) at h₁
  have h₂ (z : Choice k) : 0 ≤ z.factor x t :=
    div_nonneg (mul_nonneg z.hl (x.hA z.j t).le) (x.m_pos z.j).le
  have h₃ : 0 ≤ core A (a.factor x t) (b.factor x t) := by
    unfold core pairBound
    have := h₂ a
    have := h₂ b
    positivity
  have h₄ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (x.mass.hh t).le h₃)
  rw [a.amount_eq,b.amount_eq]
  unfold core majorWeight at *
  simp only [div_eq_mul_inv] at h₄ ⊢
  linarith only [h₄]

theorem shift_density (x : Sectors k) (z : Choice k) (r : Fin 6) (t : ℝ)
    {S : ℝ} (hS : 0 ≤ S) (hb : x.p t*S ≤ 2*Real.pi^2/(3*k)) :
    (z.amount x t)^2*(S*(1-x.u z.j t))/denominator x r t ≤ lossCost k*z.loss x t := by
  have hp := x.hp t
  have hu := sub_nonneg.mpr (x.u_lt_one z.j t).le
  have hB : 0 < B := by unfold B; norm_num
  have hw := mul_nonneg (sq_nonneg (z.amount x t)) hu
  have h := mul_le_mul_of_nonneg_left hb hw
  refine (div_le_div_of_nonneg_left (by positivity) hB (denominator_lower x r t)).trans ?_
  unfold lossCost Choice.loss
  have hk := x.hkR
  field_simp
  field_simp at h
  linarith only [h]

theorem compare (x : Sectors k) (a b : Choice k) (r : Fin 6) (t : ℝ)
    {A S W : ℝ} (ha : 0 ≤ A) (hS : 0 ≤ S) (hb : x.p t*S ≤ 2*Real.pi^2/(3*k))
    (hw : W^2 ≤ core A (a.amount x t) (b.amount x t)
      + (a.amount x t)^2*(S*(1-x.u a.j t)) + (b.amount x t)^2*(S*(1-x.u b.j t))) :
    W^2/denominator x r t ≤ upper x a b ((constants r).d/2000) A t := by
  refine (div_le_div_of_nonneg_right hw (denominator_pos x r t).le).trans ?_
  rw [add_div,add_div]
  unfold upper
  linarith only [core_density x a b r ha t,shift_density x a r t hS hb,
    shift_density x b r t hS hb]

theorem spatial_of_comparison (x : Sectors k) (a b : Choice k) (r : Fin 6)
    (hr : (constants r).HasOrder k) {W : ℝ → ℝ} {A : ℝ}
    (ha : 0 ≤ A) (ha' : A ≤ angularUpper k) (ha'' : A ≤ 2)
    (hm : AEStronglyMeasurable (fun t => W t^2 / denominator x r t) volume)
    (hw : ∀ t, W t^2 / denominator x r t ≤ upper x a b ((constants r).d/2000) A t) :
    Integrable (fun t => W t^2 / denominator x r t) ∧
    (∫ t, W t^2 / denominator x r t) / 4 ≤ rowPrice r := by
  obtain ⟨hi,h⟩ := upper_integral x a b r hr ha ha' ha''
  have hn (t : ℝ) := div_nonneg (sq_nonneg (W t)) (denominator_pos x r t).le
  have he := (integral_mono_of_nonneg (ae_of_all _ hn) hi (ae_of_all _ hw)).trans h
  refine ⟨hi.mono' hm (ae_of_all _ fun t => ?_),by linarith only [he]⟩
  rw [Real.norm_of_nonneg (hn t)]
  exact hw t

end
end HeunSpectralTrees.Spatial
