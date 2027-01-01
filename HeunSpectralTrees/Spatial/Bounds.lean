module

public import HeunSpectralTrees.Spatial.Widths
public import HeunSpectralTrees.Spatial.Paired

@[expose] public section

/-! # Spatial norms for two distinct sectors -/

namespace HeunSpectralTrees.Spatial

open Real Finite.High Phase MeasureTheory

noncomputable section

variable {k : ℕ} (x : Sectors k) (a b : Choice k)

/-- Dual norm of the difference of the two scaled sector means. -/
def W (t : ℝ) := Real.sqrt (magnitude (width x a.j t) (width x b.j t)
    (a.amount x t) (b.amount x t))

theorem W_cont : Continuous (W x a b) := by
  have hl := width_cont x a.j
  have hr := width_cont x b.j
  have hm := mean_continuous.comp hl
  have hn := mean_continuous.comp hr
  have hu := mean_continuous.comp (hl.add hr)
  have hc := a.amount_cont x
  have hd := b.amount_cont x
  have ht := (hl.add hr).mul (((hm.sub hu).div hr (fun t => (width_pos x b.j t).ne')).add
    ((hn.sub hu).div hl (fun t => (width_pos x a.j t).ne')))
  exact (((hc.sub hd).mul ((hc.mul hm).sub (hd.mul hn))).add ((hc.mul hd).mul ht)).sqrt

theorem W_nonneg (t : ℝ) : 0 ≤ W x a b t := Real.sqrt_nonneg _

variable (hj : a.j ≠ b.j)
include hj

theorem W_sq (t : ℝ) : W x a b t ^ 2 = magnitude (width x a.j t) (width x b.j t)
    (a.amount x t) (b.amount x t) :=
  Real.sq_sqrt (magnitude_nonneg _ _ (width_pos x a.j t) (width_pos x b.j t)
    (width_pair x a.j hj t))

theorem W_pointwise (r : Fin 6) (hr : (constants r).HasOrder k) (t : ℝ) :
    W x a b t ≤ ((x.mass.profile t).datum r hr).W := by
  have hp := width_pos x a.j t
  have hq := width_pos x b.j t
  have hs := width_pair x a.j hj t
  have h₁ := mean_range (x := width x a.j t) ⟨hp.le,by linarith⟩
  have h₂ := mean_range (x := width x b.j t) ⟨hq.le,by linarith⟩
  exact pointwise_norm (x.mass.profile t) (a.amount_nonneg x t) (b.amount_nonneg x t)
    (a.amount_cap x t) (b.amount_cap x t) h₁.1 h₂.1 h₁.2 h₂.2
    (distance_bound hp hq hs) (W_sq x a b hj t) r hr

theorem W_density (r : Fin 6) (t : ℝ) :
    W x a b t^2 / denominator x r t ≤
      upper x a b ((constants r).d/2000) (mean (1/((k:ℝ)+1))) t := by
  have hp := width_pos x a.j t
  have hq := width_pos x b.j t
  have hs := width_pair x a.j hj t
  obtain ⟨hl,hl'⟩ := width_bounds x a.j t (by linarith)
  obtain ⟨hm,hm'⟩ := width_bounds x b.j t (by linarith)
  have hk := x.hkR
  have ht := x.hp t
  have h₀ : 0 ≤ shiftSlope x t := by unfold shiftSlope; positivity
  have h₁ : x.p t * shiftSlope x t ≤ 2*π^2/(3*k) := by unfold shiftSlope; field_simp; exact le_rfl
  apply compare x a b r t (mean_range (initial_range k)).1 h₀ h₁
  rw [W_sq x a b hj t]
  exact pair_shift (a.amount_nonneg x t) (b.amount_nonneg x t) hl hm hl' hm'
    (ref_upper x t) (distance_bound hp hq hs)

theorem W_integral (r : Fin 6) (hr : (constants r).HasOrder k) :
    Integrable (fun t => W x a b t^2 / denominator x r t) ∧
    (∫ t, W x a b t^2 / denominator x r t) / 4 ≤ rowPrice r := by
  have hc := ((W_cont x a b).pow 2).div (denominator_cont x r)
    (fun t => (denominator_pos x r t).ne')
  have ha := mean_range (initial_range k)
  exact spatial_of_comparison x a b r hr ha.1 (initial_angular x.hk) ha.2
    hc.aestronglyMeasurable (W_density x a b hj r)

end
end HeunSpectralTrees.Spatial
