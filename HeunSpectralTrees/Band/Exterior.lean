module

public import HeunSpectralTrees.Band.Moments
public import HeunSpectralTrees.Band.Enclosure
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Normalized log determinants on the exterior -/
@[expose] public noncomputable section
namespace HeunSpectralTrees

open Polynomial Filter Topology MeasureTheory

/-- Logarithmic series summed before normalization. -/
theorem exterior_series (s : Multiset ℂ) {t : ℂ} (ht : 0 < ‖t‖)
    (hs : ∀ z ∈ s, ‖z‖ < ‖t‖) :
    HasSum (fun m : ℕ => ((s.map fun z => z^(m+1)).sum / t^(m+1)) / (m+1))
      ((s.map fun z => -Complex.log (1 - z/t)).sum) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hz : ‖z/t‖ < 1 := by
      rw [norm_div, div_lt_one ht]
      exact hs z (Multiset.mem_cons_self _ _)
    have h := (Complex.hasSum_taylorSeries_neg_log' hz).add
      (ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx)))
    simpa only [Multiset.map_cons, Multiset.sum_cons, add_div, div_pow] using h

theorem log_product_exterior (s : Multiset ℂ) {t : ℂ} (ht : 0 < ‖t‖)
    (hs : ∀ z ∈ s, ‖z‖ < ‖t‖) :
    Real.log ‖(s.map (t - ·)).prod‖ = s.card * Real.log ‖t‖ -
      ((s.map fun z => -Complex.log (1 - z/t)).sum).re := by
  have hprod (w : Multiset ℂ) (hw : ∀ z ∈ w, ‖z‖ < ‖t‖) :
      (w.map (t - ·)).prod ≠ 0 := by
    apply Multiset.prod_ne_zero
    intro hx
    obtain ⟨z,hz,he⟩ := Multiset.mem_map.mp hx
    exact (hw z hz).ne (congrArg norm (sub_eq_zero.mp he).symm)
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hsub := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    have htz : t - z ≠ 0 := sub_ne_zero.mpr fun he =>
      (hs z (Multiset.mem_cons_self _ _)).ne (congrArg norm he.symm)
    have hlog : Real.log ‖1 - z / t‖ = Real.log ‖t-z‖ - Real.log ‖t‖ := by
      rw [show (1 - z / t) = (t - z) / t by
        rw [sub_div, div_self (norm_pos_iff.mp ht)], norm_div]
      exact Real.log_div (norm_ne_zero_iff.mpr htz) ht.ne'
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr htz) (norm_ne_zero_iff.mpr (hprod s hsub)),
      ih hsub, Multiset.map_cons, Multiset.sum_cons, Complex.add_re, Complex.neg_re,
      Complex.log_re, hlog, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    ring

theorem norm_roots_power_sum {R : ℝ} (_hR : 0 ≤ R) (s : Multiset ℂ)
    (hs : ∀ z ∈ s, ‖z‖ ≤ R) (m : ℕ) :
    ‖(s.map (fun z => z^m)).sum‖ ≤ s.card * R^m := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, add_comm (_ * _)]
    exact (norm_add_le _ _).trans (add_le_add
      (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hs z (by simp)) _)
      (ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))))

namespace Operator
variable {k : ℕ} (A : Operator k)

def logDet (n : ℕ) (t : ℂ) : ℝ :=
  Real.log ‖(A.matrix n).charpoly.eval t‖ / ((n : ℝ)+1)

def exteriorTerm (t : ℂ) (n m : ℕ) : ℂ :=
  ((∫ z, z^(m+1) ∂(A.spectralMeasure n : Measure ℂ)) / t^(m+1)) / (m+1)

theorem logDet_eq {n : ℕ} {t : ℂ} (ht : 0 < ‖t‖)
    (hs : ∀ z ∈ A.spectralRoots n, ‖z‖ < ‖t‖) :
    A.logDet n t = Real.log ‖t‖ - (∑' m, A.exteriorTerm t n m).re := by
  have h := (exterior_series _ ht hs).div_const (((n+1:ℕ) : ℂ))
  have he : (∑' m, A.exteriorTerm t n m) =
      ((A.spectralRoots n).map fun z => -Complex.log (1 - z/t)).sum / (((n+1:ℕ) : ℂ)) := by
    rw [← h.tsum_eq]
    apply tsum_congr
    intro m
    rw [exteriorTerm, integral_spectralMeasure, Nat.cast_add, Nat.cast_one]
    simp only [div_eq_mul_inv]
    ring
  rw [logDet, (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (A.matrix n).charpoly_monic,
    he, Complex.div_natCast_re]
  change Real.log ‖((A.spectralRoots n).map (t - ·)).prod‖ / _ = _
  rw [log_product_exterior _ ht hs, spectralRoots_card, Nat.cast_add, Nat.cast_one,
    sub_div, mul_div_cancel_left₀ _ (by positivity : (n:ℝ)+1 ≠ 0)]

theorem exteriorTerm_bound {n : ℕ} {t : ℂ} {R : ℝ} (hR : 0 < R)
    (hs : ∀ z ∈ A.spectralRoots n, ‖z‖ ≤ R) (m : ℕ) :
    ‖A.exteriorTerm t n m‖ ≤ (R / ‖t‖)^(m+1) := by
  have hh := norm_roots_power_sum hR.le _ hs (m+1)
  rw [spectralRoots_card, Nat.cast_add, Nat.cast_one] at hh
  have hc (i : ℕ) : ‖(i:ℂ)+1‖ = (i:ℝ)+1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (i+1)
  rw [exteriorTerm, integral_spectralMeasure, norm_div, norm_div, norm_div, hc, hc,
    norm_pow, div_pow]
  apply le_trans (div_le_self (by positivity) (by simp))
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (div_le_iff₀ (by positivity)).mpr ((hh.trans_eq (mul_comm _ _)))

theorem CoefficientsTendsto.exterior_of_bound {B : ℕ → Operator k} {N : ℕ → ℕ}
    (hB : CoefficientsTendsto B A) (hN : Tendsto N atTop atTop)
    {R : ℝ} (hR : 0 < R)
    (hbound : ∀ᶠ i in atTop, ∀ z ∈ (B i).spectralRoots (N i), ‖z‖ ≤ R)
    (t : ℂ) (ht : R < ‖t‖) :
    Tendsto (fun a => (B a).logDet (N a) t) atTop
      (𝓝 (Real.log ‖t‖ - (∑' m : ℕ, A.moment (m+1) / t^(m+1) / (m+1)).re)) := by
  have hp := hR.trans ht
  have hs : Summable (fun m : ℕ => (R / ‖t‖)^(m+1)) := by
    simp_rw [pow_succ]
    exact (summable_geometric_of_lt_one (by positivity) ((div_lt_one hp).mpr ht)).mul_right _
  have h := tendsto_tsum_of_dominated_convergence
    (f := fun a m => (B a).exteriorTerm t (N a) m)
    (g := fun m => A.moment (m+1) / t^(m+1) / (m+1)) hs
    (fun m => ((CoefficientsTendsto.moments A hB hN (m+1)).div_const _).div_const _)
    (hbound.mono fun a ha => (B a).exteriorTerm_bound (t := t) hR ha)
  refine (tendsto_const_nhds.sub (Complex.continuous_re.continuousAt.tendsto.comp h)).congr' ?_
  filter_upwards [hbound] with a ha
  exact ((B a).logDet_eq hp (fun z hz => (ha z hz).trans_lt ht)).symm

theorem CoefficientsTendsto.exterior {B : ℕ → Operator k} {N : ℕ → ℕ}
    (hB : CoefficientsTendsto B A) (hN : Tendsto N atTop atTop) :
    ∃ R : ℝ, 0 < R ∧ ∀ t : ℂ, R < ‖t‖ →
      Tendsto (fun a => (B a).logDet (N a) t) atTop
        (𝓝 (Real.log ‖t‖ - (∑' m : ℕ, A.moment (m+1) / t^(m+1) / (m+1)).re)) := by
  obtain ⟨R,hR,hbound⟩ := hB.spectra_bounded hN
  exact ⟨R,hR, hB.exterior_of_bound A hN hR hbound⟩

end Operator
end HeunSpectralTrees
