module
public import HeunSpectralTrees.LowContact.HalfResidue
import Mathlib.Tactic.Linarith

/-! # Limits of the three boundary terms -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Hull
open Real Set MeasureTheory Filter
open scoped Topology


def bottom (A : ℂ → ℂ) (z : ℂ) (R : ℝ) := edge (pull A z) 0 R

def roof (T : ℂ) (A : ℂ → ℂ) (z : ℂ) (R : ℝ) := edge (pull A z) T (T+R)

def flux (T : ℂ) (A : ℂ → ℂ) (z : ℂ) (R : ℝ) :=
  bottom A z R - roof T A z R - edge (pull A z) 0 T

variable {T a : ℂ} {A : ℂ → ℂ} {z : ℂ}

theorem flux_limit (hc : Chart T A) {b : ℂ}
    (hr : ∀ᶠ R in atTop, rim (pull A z) T R = b) :
    Tendsto (flux T A z) atTop (𝓝 b) := by
  have he := (tendsto_const_nhds (x := b)).sub (chart_end hc z)
  rw [sub_zero] at he
  refine he.congr' ?_
  filter_upwards [hr] with R h
  rw [← h,rim,flux,bottom,roof]
  ring

theorem flux_pole (hc : Chart T A) (h : T.im ≠ 0) (ha : a ∈ W T) :
    Tendsto (flux T A (A a)) atTop (𝓝 ((-(deriv A a)⁻¹)*(orientation T*(2*π*Complex.I)))) :=
  flux_limit hc ((eventually_gt_atTop (pos T a)).mono fun _ hr => chart_residue hc h ha hr)

theorem flux_away (hc : Chart T A) (h : T.im ≠ 0)
    (hz : ∀ w ∈ closure (W T), A w ≠ z) :
    Tendsto (flux T A z) atTop (𝓝 0) :=
  flux_limit hc ((eventually_ge_atTop 0).mono fun _ hr => chart_away hc h hr hz)

theorem bottom_eq {B : ℂ → ℂ} (he : ∀ u : ℝ, 0 ≤ u → A u = B u)
    (z : ℂ) {R : ℝ} (hr : 0 ≤ R) : bottom A z R = bottom B z R := by
  apply integral_congr_ae
  filter_upwards [on_piece] with t ht
  simp only [pull,side,sub_zero,zero_add,← Complex.ofReal_mul,he _ (mul_nonneg ht.1.le hr)]

theorem roof_eq {B : ℂ → ℂ} {S : ℂ} (he : ∀ u : ℝ, 0 ≤ u → A (T+u) = B (S+u))
    (z : ℂ) {R : ℝ} (hr : 0 ≤ R) : roof T A z R = roof S B z R := by
  apply integral_congr_ae
  filter_upwards [on_piece] with t ht
  simp only [pull,side,add_sub_cancel_left,← Complex.ofReal_mul,he _ (mul_nonneg ht.1.le hr)]

theorem axis_eq {γ : ℝ → ℂ} (he : ∀ t ∈ time, A (t*T)=γ t)
    (z : ℂ) : edge (pull A z) 0 T = T*(∫ s in Ioo (0:ℝ) 1, (z-γ s)⁻¹) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [on_piece] with t ht
  simp only [pull,side,sub_zero,zero_add,he t (Ioo_subset_Icc_self ht)]

end HeunSpectralTrees.LowContact.Hull
