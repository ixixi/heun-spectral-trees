module

public import HeunSpectralTrees.Finite.HighChartEnds
public import HeunSpectralTrees.Finite.HighHolomorphic
public import HeunSpectralTrees.Finite.HighLimitAngle

@[expose] public section

/-! # End behavior of the time-to-strip change of variables -/

namespace HeunSpectralTrees.Finite.High

open Real Filter Set Topology

noncomputable section

variable {k : ℕ}

def rateScale (x : Sectors k) (i : Fin (k+1)) (t : ℝ) :=
  (↑((k:ℝ)*Phase.width x i t):ℂ)

theorem rateScale_ne (x : Sectors k) (i : Fin (k+1)) (t : ℝ) : rateScale x i t ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (mul_pos x.hkR (Phase.width_pos x i t)).ne'

theorem rateScale_formula (x : Sectors k) (i : Fin (k+1)) (t : ℝ) :
    rateScale x i t = (x.ρ i t:ℂ)/↑(x.s t * x.p t) := by
  rw [← Complex.ofReal_div,rateScale,Phase.width,Sectors.u]
  congr 1
  field_simp [x.hkR.ne']

theorem rateScale_bot (x : Sectors k) (i : Fin (k+1)) :
    Tendsto (rateScale x i) atBot (𝓝 (Strip.apexPower k)) := by
  have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((apex_width x i).const_mul (k:ℝ))
  rw [Strip.apexPower,P,div_div_eq_mul_div,one_mul]
  rw [mul_one_div] at ht
  exact ht

theorem rateScale_top (x : Sectors k) (hc : x.cylinder = 1) (i : Fin (k+1)) :
    Tendsto (rateScale x i) atTop (𝓝 (x.r i:ℂ)) := by
  have ht := (cylinder_width x i).const_mul (k:ℝ)
  have hs : x.radiusSum = (k:ℝ) := by
    rw [Sectors.cylinder,div_eq_iff x.hkR.ne',one_mul] at hc
    exact hc
  rw [hs,mul_div_cancel₀ _ x.hkR.ne'] at ht
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp ht

namespace Radii

variable (r : Radii k) (i : Fin (k+1))

theorem coordinate_bot :
    Tendsto (fun t => r.coordinate i (r.sectors.clock.s t)) atBot atBot := by
  have hs := tendsto_nhdsWithin_iff.mpr ⟨r.sectors.clock.sBot,
    (Eventually.of_forall r.sectors.clock.hs :
      ∀ᶠ t in atBot, r.sectors.clock.s t ∈ Ioi 0)⟩
  exact (Strip.stripMap r.hk0 (r.hr i)).symm.tendsto_atBot.comp
    (tendsto_log_nhdsGT_zero.comp hs)

theorem coordinate_top :
    Tendsto (fun t => r.coordinate i (r.sectors.clock.s t)) atTop atTop :=
  (Strip.stripMap r.hk0 (r.hr i)).symm.tendsto_atTop.comp
    (tendsto_log_atTop.comp r.sectors.clock.sTop)

theorem cylinder_lengths (hk : 5 ≤ k) (ℓ : Fin (k+1) → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (hs : ∑ i, ℓ i * sin (π/k) = π) :
    (ofLengths hk ℓ hℓ).sectors.cylinder = 1 := by
  have hp : (0:ℝ) < k := by positivity
  change (∑ i, ℓ i*sin (π/k)/(π/k))/(k:ℝ) = 1
  rw [← Finset.sum_div,hs]
  field_simp

end Radii
end
end HeunSpectralTrees.Finite.High
