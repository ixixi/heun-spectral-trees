module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Branches on one slit disk
-/

@[expose] public noncomputable section

open Filter Topology Complex Metric Polynomial Set
open scoped ComplexConjugate

namespace HeunSpectralTrees.Selection

variable {k n : ℕ} {p x a z : ℂ} {r R : ℝ}

theorem generic_axis (hk : 0 < k) :
    ∃ p : ℂ, ‖p‖ = 1 ∧ ∀ a : ℂ, a^k = 1 → (conj a / p).im ≠ 0 := by
  obtain ⟨p,hp⟩ := IsAlgClosed.exists_pow_nat_eq (-1:ℂ) (mul_pos hk zero_lt_two)
  refine ⟨p,?_,?_⟩
  · apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (mul_pos hk zero_lt_two).ne').mp
    rw [← norm_pow,hp,norm_neg,norm_one,one_pow]
  intro a ha him
  let y := conj a / p
  have hy : y ^ (k*2) = -1 := by
    unfold y
    rw [div_pow,hp,pow_mul,← map_pow,ha,map_one,one_pow]
    simp
  have hy' : y = (y.re:ℂ) := Complex.ext rfl him
  rw [hy',← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_neg,
    Complex.ofReal_inj,pow_mul] at hy
  exact (sq_nonneg (y.re^k)).not_gt (hy.trans_lt (by norm_num))

def slitDisk (p : ℂ) (r : ℝ) := {z : ℂ | ‖z‖ < r ∧ z/p ∈ slitPlane}

def rootLift (n : ℕ) (p x z : ℂ) := x * ((z/p)^((n:ℂ)⁻¹))

theorem slitDisk_open (p : ℂ) (r : ℝ) : IsOpen (slitDisk p r) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_slitPlane.preimage (continuous_id'.div_const p))

theorem rootLift_pow (hn : 0 < n) (hp : p ≠ 0) (hx : x^n = p) (z : ℂ) :
    rootLift n p x z ^ n = z := by
  rw [rootLift,mul_pow,hx,Complex.cpow_nat_inv_pow _ hn.ne',mul_div_cancel₀ _ hp]

theorem rootLift_analytic (x : ℂ) (n : ℕ) (hz : z/p ∈ slitPlane) :
    AnalyticAt ℂ (rootLift n p x) z :=
  analyticAt_const.mul ((show AnalyticAt ℂ (fun s ↦ s/p) z from analyticAt_id.div_const).cpow analyticAt_const hz)

theorem rootLift_mem (hn : 0 < n) (hp : p ≠ 0) (hx : x^n = p)
    (hR : 0 < R) (hz : z ∈ slitDisk p (R^n)) :
    rootLift n p x z ∈ ball 0 R ∧ rootLift n p x z ≠ 0 := by
  have he := rootLift_pow hn hp hx z
  constructor
  · rw [mem_ball,dist_zero_right]
    exact lt_of_pow_lt_pow_left₀ n hR.le (by rw [← norm_pow,he]; exact hz.1)
  · intro h
    apply slitPlane_ne_zero hz.2
    rw [← he,h,zero_pow hn.ne',zero_div]

theorem slitDisk_avoid (hp : p ≠ 0) (hs : 0 < r) (hr : r < R) (hp₁ : ‖p‖ = 1) :
    (r:ℂ)*p ∈ slitDisk p R := by
  simp [slitDisk,Complex.norm_real,abs_of_pos hs,hp₁,hr,mul_div_cancel_right₀ _ hp,hs]

theorem slitDisk_segment {s : ℝ} (hp : ‖p‖ = 1) (ha : ‖a‖ = 1)
    (hpa : (conj a/p).im ≠ 0) (hs : 0 < s) (hsR : s < R) (hr : 0 < r) (hrR : r < R) :
    segment ℝ ((s:ℂ)*p) ((r:ℂ)*conj a) ⊆ slitDisk p R := by
  have hp₀ : p ≠ 0 := norm_pos_iff.mp (hp.symm ▸ zero_lt_one)
  have hx := slitDisk_avoid hp₀ hs hsR hp
  have hx' : (s:ℂ)*p ∈ ball (0:ℂ) R := by rw [mem_ball,dist_zero_right]; exact hx.1
  have hy' : (r:ℂ)*conj a ∈ ball (0:ℂ) R := by
    simp [mem_ball,Complex.norm_real,abs_of_pos hr,ha,hrR]
  intro w hw
  refine ⟨by simpa [mem_ball] using (convex_ball (0:ℂ) R).segment_subset hx' hy' hw,?_⟩
  rcases hw with ⟨b,d,_,_,hbd,rfl⟩
  by_cases hd : d = 0
  · subst d
    simp only [add_zero] at hbd
    simpa [hbd] using hx.2
  apply Or.inr
  rw [add_div,smul_div_assoc,smul_div_assoc,mul_div_cancel_right₀ _ hp₀,
    mul_div_assoc,add_im,smul_im,smul_im,ofReal_im,mul_im,ofReal_im,ofReal_re,zero_mul,add_zero,smul_eq_mul,smul_eq_mul,
    mul_zero,zero_add]
  exact mul_ne_zero hd (mul_ne_zero hr.ne' hpa)

end HeunSpectralTrees.Selection
