module

public import HeunSpectralTrees.Spatial.SectorMixture
public import HeunSpectralTrees.Spatial.CutEnergy
public import HeunSpectralTrees.Spatial.AllRows

@[expose] public section

/-! # Applying the cutoff estimates to the actual pair of sectors -/

namespace HeunSpectralTrees.Spatial

open Set MeasureTheory
open HeunSpectralTrees.Finite.High

noncomputable section

variable {k : ℕ} {A e price : ℝ}

theorem ordered_spikes (s : Mass k) (he : 0 ≤ e) (hb : CutBound k e A price)
    {t u : ℝ} (hu : u ≤ t) :
    energy (majorWeight s e) A (spike (quantile s) t) (spike (quantile s) u) ≤
      4*price - shift k := by
  rw [spike_double (majorWeight_integrable s he) A hu (quantile_pos s t) (quantile_pos s u),
    majorWeight_integral s he,majorWeight_integral s he]
  exact le_sub_iff_add_le.mpr (hb.double _ (profile_range s t) _
    ⟨profile_antitone s hu,(profile_range s u).2⟩)

theorem cutoff_mixture (s : Mass k) (he : 0 ≤ e) (ha : 0 ≤ A)
    (hb : CutBound k e A price) {a b : ℝ → ℝ}
    (h₁ : Mixture (baseMass s) a) (h₂ : Mixture (baseMass s) b) :
    energy (majorWeight s e) A a b ≤ 4*price - shift k := by
  have hh : Integrable (baseMass s) := s.integrable_h.div_const _
  refine energy_mixture hh (quantile_pos s) (baseMass_integral s)
    (majorWeight_integrable s he) (majorWeight_nonneg s he) ha h₁ h₂ ?_ ?_ ?_
  · have hx := profile_range s 0
    exact (mul_nonneg ha (normalized_nonneg he hx)).trans
      (le_sub_iff_add_le.mpr (hb.single _ hx))
  · intro t
    rw [spike_single,majorWeight_integral s he]
    exact le_sub_iff_add_le.mpr (hb.single _ (profile_range s t))
  · intro t u
    rcases le_total u t with h|h
    · exact ordered_spikes s he hb h
    · rw [energy_swap]
      exact ordered_spikes s he hb h

def upper (x : Sectors k) (a b : Choice k) (e A t : ℝ) :=
  majorWeight x.mass e t * core A (a.factor x t) (b.factor x t) +
  lossCost k * (a.loss x t + b.loss x t)

theorem upper_integral (x : Sectors k) (a b : Choice k) (r : Fin 6)
    (hr : (constants r).HasOrder k) (ha : 0 ≤ A) (ha' : A ≤ angularUpper k) (ha'' : A ≤ 2) :
    Integrable (upper x a b ((constants r).d/(2000:ℝ)) A) ∧
    (∫ t, upper x a b ((constants r).d/(2000:ℝ)) A t) ≤ 4*rowPrice r := by
  have he : 0 ≤ ((constants r).d:ℝ)/2000 := by linarith [(Coefficients.constants_bounds r).1]
  have hw := majorWeight_integrable x.mass he
  have hi := energy_integrable hw (a.factor_bounded x) (b.factor_bounded x) A
  have hm := cutoff_mixture x.mass he ha (cutoff_table r hr ha' ha'')
    (a.factor_mixture x) (b.factor_mixture x)
  obtain ⟨hj,h⟩ := shift_bound x a b
  refine ⟨hi.add hj,?_⟩
  unfold upper
  rw [integral_add hi hj]
  exact (add_le_add hm h).trans (by linarith)

end
end HeunSpectralTrees.Spatial
