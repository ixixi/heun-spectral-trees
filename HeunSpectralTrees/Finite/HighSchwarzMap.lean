module

public import HeunSpectralTrees.Finite.HighSchwarzHeight

@[expose] public section

/-! # Image of the open half-strip and exclusion of its finite boundary -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

variable {k : ℕ} {r : ℝ}

theorem U_slant_pos (hk : 2 < k) (hr : 0 < r) (x : ℝ) {y : ℝ} (hy : y ∈ Ioo 0 (π/k)) :
    0 < oblique k (U k r (x+y*I)) := by
  have h : 1 < k := by omega
  let f := Low.lineAt (D k r) y
  have hi : IntegrableOn f (Iic x) := D_integrable h hr y x
  have hg : IntegrableOn (fun t => oblique k (f t)) (Iic x) :=
    ((Integrable.re hi).mul_const _).sub ((Integrable.im hi).mul_const _)
  have hp (t : ℝ) : 0 < oblique k (f t) := sub_pos.mpr
    (D_slope (z := (t:ℂ)+y*I) hk hr (by simpa [slit]))
  rw [U_oblique h hr]
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun t => (hp t).le) hg).mpr
  have hu : Function.support (fun t => oblique k (f t)) = univ :=
    eq_univ_of_forall fun t => (hp t).ne'
  rw [hu,univ_inter]
  simp

theorem U_maps (hk : 2 < k) (hr : 0 < r) : MapsTo (U k r) (slit k) (H k r) := by
  intro z hz
  have hh := U_height (x := z.re) hk hr hz
  have ho := U_slant_pos hk hr z.re hz
  rw [re_add_im] at hh ho
  exact ⟨hh.1,hh.2,sub_pos.mp ho⟩

theorem U_interior (hk : 2 < k) (hr : 0 < r) {z : ℂ}
    (hz : z ∈ enclosed k) (hu : U k r z ∈ H k r) : z ∈ slit k := by
  have h : 1 < k := by omega
  have hp := hu.1
  have hh := hu.2.1
  have ho := sub_pos.mpr hu.2.2
  change 0 < oblique k (U k r z) at ho
  constructor
  · exact lt_of_le_of_ne hz.1 fun e => by
      rw [← re_add_im z,← e,ofReal_zero,zero_mul,add_zero,U_real,ofReal_im] at hp
      exact lt_irrefl _ hp
  exact lt_of_le_of_ne hz.2 fun e => by
    rcases le_total z.re 0 with hx|hx
    · rw [← re_add_im z,e,U_slant h hr hx] at ho
      exact lt_irrefl _ ho
    rw [← re_add_im z,e,U_horizontal_im h hr hx,tip_height h hr] at hh
    exact lt_irrefl _ hh

end
end HeunSpectralTrees.Finite.High.Strip
