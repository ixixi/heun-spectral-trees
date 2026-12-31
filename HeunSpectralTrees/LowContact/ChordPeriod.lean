module
public import HeunSpectralTrees.LowContact.ChordDensity
import Mathlib.Tactic.Linarith

/-! # The chord integral, including its singular endpoints -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Sector
open Set Real MeasureTheory Filter

variable (s : Sector)

def periodD := ∫ t : ℝ, s.chordForm (s.point t) ∂pieceMeasure

theorem chord_integrable (hx : 0 < s.x) (hb : s.B ≠ s.X) (hb' : s.B ≠ s.Y) :
    Integrable (fun t => s.chordForm (s.point t)) pieceMeasure := by
  have ht := beta_integrable (r := -((4:ℝ)⁻¹)) (s := -((4:ℝ)⁻¹))
    (f := fun _ => 1) (by norm_num) (by norm_num) continuousOn_const
  simp only [mul_one] at ht
  obtain ⟨c,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn (s.norm_smooth_cont hx hb hb')
  have he : ∀ᵐ t ∂pieceMeasure, ‖s.smoothPart t‖ ≤ c := by
    filter_upwards [on_piece] with t ht
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using hc t (Ioo_subset_Icc_self ht)
  apply (ht.mul_bdd ((s.smooth_cont hx).aestronglyMeasurable measurableSet_Ioo) he).congr
  filter_upwards [on_piece] with t ht using (s.extract ht).symm

theorem periodD_mean (hx : 0 < s.x) (hb : s.B ≠ s.X) (hb' : s.B ≠ s.Y) :
    ∃ a, Phase s.periodD (a/4) ∧ Bounds s.onChord a := by
  apply s.chord_mean (s.chord_integrable hx hb hb') hx
  filter_upwards [on_piece] with t ht using
    ⟨t,ht.1,ht.2,rfl,s.point_avoids (Ioo_subset_Icc_self ht) hx hb hb'⟩

end HeunSpectralTrees.LowContact.Sector
