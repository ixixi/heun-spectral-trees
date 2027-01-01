module

public import HeunSpectralTrees.LowContact.Wedge
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

/-! # A transverse approach from the interior of a half-sector -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology HeunSpectralTrees.LowContact.Hull
noncomputable section

variable {t : ℝ} {T d : ℂ} {L : ℝ → ℂ}

theorem pos_of_side (hs : (d/T).im*T.im < 0) : 0 < pos T d := by
  have hn : T.im ≠ 0 := right_ne_zero_of_mul (ne_of_lt hs)
  have htn : T ≠ 0 := fun h => hn (by rw [h];rfl)
  have he : pos T d * T.im^2 = -((d/T).im*T.im)*normSq T := by
    rw [pos,ht,Complex.div_im,normSq_apply]
    have hh : T.re * T.re + T.im * T.im ≠ 0 := (normSq_pos.mpr htn).ne'
    field_simp
    ring
  exact pos_of_mul_pos_left (he.symm ▸ mul_pos (neg_pos.mpr hs) (normSq_pos.mpr htn))
    (sq_nonneg _)

theorem enter_region (hT : T.im ≠ 0) (ht' : t ∈ Ioo (0:ℝ) 1)
    (he : L 0 = (t:ℂ)*T) (hl : HasDerivAt L d 0) (hs : (d/T).im*T.im < 0) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), L ε ∈ W T := by
  have hc : Continuous (ht T) := by unfold ht;fun_prop
  have hp : Continuous (pos T) := by unfold pos ht;fun_prop
  have hu : Tendsto (fun ε => ht T (L ε)) (𝓝[>] 0) (𝓝 t) := by
    have hu' := hc.continuousAt.tendsto.comp
      (hl.continuousAt.continuousWithinAt (s := Ioi 0)).tendsto
    simpa [Function.comp_def,he,ht,hT] using hu'
  have h := hp.continuousAt.tendsto.comp hl.tendsto_slope_zero_right
  filter_upwards [hu.eventually (Ioo_mem_nhds ht'.1 ht'.2),
    h.eventually (lt_mem_nhds (pos_of_side hs)),self_mem_nhdsWithin] with ε h₁ h₂ hε
  refine ⟨h₁.1,h₁.2,?_⟩
  have he' : pos T (ε⁻¹ • (L (0+ε)-L 0)) = ε⁻¹ * pos T (L ε) := by
    simp [pos,ht,he]
    field_simp
    ring
  apply pos_of_mul_pos_right _ (inv_nonneg.mpr (le_of_lt hε))
  rw [← he']
  exact h₂

end
end HeunSpectralTrees.LowRadial
