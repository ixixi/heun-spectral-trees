module

public import HeunSpectralTrees.Finite.HighRayOrientation
public import HeunSpectralTrees.Finite.HighUniformRate

@[expose] public section

/-! # The endpoint hypotheses of the atlas from physical charts -/

namespace HeunSpectralTrees.Finite.High.Developing

open Real Set Topology Filter Strip

noncomputable section

variable {k : ℕ} {r : Radii k} {Γ : Fin (k+1) → ℝ → ℂ} (d : Developing r Γ 0)

theorem relative {l : Filter ℝ} {a : Fin (k+1) → ℂ}
    (ha : ∀ i, a i ≠ 0)
    (hf : ∀ i, Tendsto (fun z => -quotient (d.F i) z) (endOf (both k) l) (𝓝 (a i)))
    (hu : ∀ i, Tendsto (fun t => r.coordinate i (r.sectors.clock.s t)) l l)
    (hb : ∀ i, Tendsto (rateScale r.sectors.clock i) l (𝓝 (a i))) :
    RelativeEnd r.sectors.clock (r.pullback d.F) l := by
  intro ε he
  refine eventually_all.mpr fun i => ?_
  filter_upwards [rate_uniform (ha i) (hf i) (hu i) (hb i) he] with t ht φ hφ
  rw [d.rate_eq i t φ hφ,norm_mul]
  exact mul_le_mul_of_nonneg_right (ht φ hφ).le (norm_nonneg _)

theorem relative_bot (h : d.LocalModels) :
    RelativeEnd r.sectors.clock (r.pullback d.F) atBot := by
  have hp : 0 < 1/P k := by have := r.hkR; unfold P; positivity
  exact d.relative (a := fun _ => apexPower k) (fun _ => Complex.ofReal_ne_zero.mpr hp.ne')
    (fun i => (d.rates h i).1) r.coordinate_bot (rateScale_bot _)

theorem relative_top (h : d.LocalModels) (hc : r.sectors.cylinder = 1) :
    RelativeEnd r.sectors.clock (r.pullback d.F) atTop :=
  d.relative (a := fun i => ↑(r.r i)) (fun i => Complex.ofReal_ne_zero.mpr (r.hr i).ne')
    (fun i => (d.rates h i).2) r.coordinate_top (rateScale_top _ hc)

end
end HeunSpectralTrees.Finite.High.Developing
