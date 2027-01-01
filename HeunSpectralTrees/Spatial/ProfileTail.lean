module

public import HeunSpectralTrees.Spatial.Tails
public import HeunSpectralTrees.Finite.HighTail

@[expose] public section

/-! # Pullback of the one-variable cutoff integral to the profile -/

namespace HeunSpectralTrees.Spatial

open HeunSpectralTrees.Finite.High
open Set MeasureTheory Filter Topology

noncomputable section

variable {k : ℕ} {e : ℝ} (s : Mass k)

def baseMass (t : ℝ) := s.h t / ((k:ℝ)+1)
def quantile (t : ℝ) := tailScale k (s.R t)
def majorWeight (e t : ℝ) := s.h t * density k e (s.R t)

theorem quantile_pos (t : ℝ) : 0 < quantile s t := by
  unfold quantile tailScale
  linarith [s.D_le t,s.hH t]

theorem baseMass_integral (t : ℝ) : (∫ x in Iic t, baseMass s x) = quantile s t := by
  have h : (∫ x in Iic t, s.h x) + s.R t = (k:ℝ)+1 := by
    rw [Mass.R,← s.mass]
    simpa [Mass.h] using integral_add_compl measurableSet_Iic s.integrable_h
  unfold baseMass quantile tailScale invN
  rw [integral_div]
  field_simp
  linarith

theorem profile_range (t : ℝ) : s.R t ∈ Ico 0 ((k:ℝ)+1) := by
  have h := quantile_pos s t
  unfold quantile tailScale invN at h
  rw [sub_pos, ← mul_div_assoc, mul_one,div_lt_one (by positivity)] at h
  exact ⟨(s.hR t).le,h⟩

theorem profile_antitone : Antitone s.R :=
  antitone_of_hasDerivAt_nonpos s.dR (fun t => neg_nonpos.mpr (s.hh t).le)

theorem tail_deriv (k : ℕ) (he : 0 ≤ e) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (tail k e) (-density k e x) x := by
  have ht : Continuous (tent k) := by unfold tent tailScale; fun_prop
  have hq : Continuous (qStar k e) := by unfold qStar; fun_prop
  have hd : Measurable (density k e) := ht.measurable.div hq.measurable
  exact intervalIntegral.integral_hasDerivAt_left (density_integrable k he hx (by positivity))
    hd.aestronglyMeasurable.stronglyMeasurableAtFilter
    (ht.continuousAt.div hq.continuousAt (qStar_pos k he hx).ne')

theorem majorWeight_nonneg (he : 0 ≤ e) (t : ℝ) : 0 ≤ majorWeight s e t :=
  mul_nonneg (s.hh t).le (density_nonneg he (Ico_subset_Icc_self (profile_range s t)))

theorem profile_tail_deriv (he : 0 ≤ e) (t : ℝ) :
    HasDerivAt (fun x => tail k e (s.R x)) (majorWeight s e t) t := by
  convert (tail_deriv k he (s.hR t).le).comp t (s.dR t) using 1
  · rfl
  unfold majorWeight
  ring

theorem profile_tail_bot (he : 0 ≤ e) :
    Tendsto (fun x => tail k e (s.R x)) atBot (𝓝 0) := by
  rw [← tail_end k e]
  exact (tail_deriv k he (by positivity : 0 ≤ (k:ℝ)+1)).continuousAt.tendsto.comp s.R_bot

theorem majorWeight_integrable (he : 0 ≤ e) : Integrable (majorWeight s e) :=
  (nonneg_primitive (profile_tail_deriv s he) (majorWeight_nonneg s he) (profile_tail_bot s he)
    ((tail_deriv k he le_rfl).continuousAt.tendsto.comp s.R_top)).1

theorem majorWeight_integral (he : 0 ≤ e) (t : ℝ) :
    (∫ x in Iic t, majorWeight s e x) = tail k e (s.R t) := by
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ => profile_tail_deriv s he x)
    (majorWeight_integrable s he).integrableOn (profile_tail_bot s he),sub_zero]

end
end HeunSpectralTrees.Spatial
