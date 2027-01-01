module

public import HeunSpectralTrees.LowContact.BankAverage
public import HeunSpectralTrees.LowRadial.Continuity

@[expose] public section

/-! # Continuity of the normalized first moment through ordered multiple contacts -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i : Fin (k+1)}

theorem normalized_formula (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) :
    normalizedW Q i = ∫ t in Ioo (0:ℝ) 1, (t:ℂ) * LowRadial.kernel i Q t := by
  rw [normalizedW,div_eq_iff (rayBase_ne Q i),radialMoment,← integral_const_mul,
    ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with t
  simp only [rayBase,tips]
  ring

theorem normalized_cont (hk : 1 < k) (i : Fin (k+1)) :
    ContinuousOn (fun Q => normalizedW Q i) {P | Good P} := by
  simp_rw [normalized_formula]
  intro Q hQ
  have hh (P : Fin (k+1) → ℂ) :
      ∀ᵐ t : ℝ ∂volume.restrict (Ioo (0:ℝ) 1),
        ‖(t:ℂ) * LowRadial.kernel i P t‖ ≤ ‖LowRadial.kernel i P t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
  have hi {P} (hp : Good P) : IntegrableOn (fun t : ℝ => (t:ℂ)*LowRadial.kernel i P t)
      (Ioo (0:ℝ) 1) := Integrable.mono (kernel_integrableOn hk i hp)
    (Complex.continuous_ofReal.aestronglyMeasurable.mul
      (kernel_integrableOn hk i hp).aestronglyMeasurable) (hh P)
  obtain ⟨C,hC⟩ := kernel_bound hQ i
  have hb := hC.mono (fun P hp => (hh P).and hp |>.mono (fun _ h => h.1.trans h.2))
  refine variable_bound (hi hQ) ?_ (dominant_integrable hk i C Q)
    (.of_forall (dominant_integrable hk i C)) hb.self_of_nhds
    (hb.filter_mono nhdsWithin_le_nhds) ?_ ?_
    (dominant_integral_cont hk i C).continuousWithinAt
  · exact eventually_mem_nhdsWithin.mono fun P hp => hi hp
  · exact (kernel_ae hQ i).mono fun _ ht => tendsto_const_nhds.mul ht.continuousWithinAt
  · exact (dominant_ae Q i C).mono fun _ ht => ht.continuousWithinAt

end Broken
end HeunSpectralTrees.LowContact.Motion
