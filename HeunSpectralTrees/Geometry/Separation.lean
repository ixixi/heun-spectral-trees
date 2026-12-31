module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Separation from the finite-dimensional energy form

Here the first two charges can stand on their own, by setting the third to
zero. The third ray, when used, follows the first two counterclockwise. The
uniform bound uses the same neighborhood of zero for all discrete gaps.
-/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Filter
open scoped ComplexConjugate Real Topology

/-- Value of the periodic Green kernel at a gap of `m` sectors. -/
def coneKernel (k m : ℕ) : ℝ :=
  Real.cos (2 * m * (π / k) - (π + π / k)) / (2 * Real.sin (π + π / k))

/-- Value of G − iG' on the increasing side, including at the cut. -/
def rayKernel (k m : ℕ) : ℂ :=
  (coneKernel k m : ℂ) + Complex.I *
    (Real.sin (2 * m * (π / k) - (π + π / k)) / (2 * Real.sin (π + π / k)) : ℝ)

/-- Successive gaps are `m`, `n`, and `k + 1 - (m+n)`, in units of 2π/k.
A common constant in the terminal cumulative sums drops out for neutral charges. -/
def chargeEnergy (k m n : ℕ) (u v w : ℂ) : ℝ :=
  (conj u * (-Complex.I * u - rayKernel k 0 * u -
      rayKernel k (k+1-m) * v - rayKernel k (k+1-(m+n)) * w) +
   conj v * (-Complex.I * (u+v) - rayKernel k m * u -
      rayKernel k 0 * v - rayKernel k (k+1-n) * w) +
   conj w * (-Complex.I * (u+v+w) - rayKernel k (m+n) * u -
      rayKernel k n * v - rayKernel k 0 * w)).re

theorem coneKernel_formula (k m : ℕ) :
    coneKernel k m = Real.cos (2 * m * (π / k) - π / k) / (2 * Real.sin (π / k)) := by
  unfold coneKernel
  rw [show 2 * m * (π / k) - (π + π / k) =
        2 * m * (π / k) - π / k - π by ring,
    Real.cos_sub_pi, add_comm π, Real.sin_add_pi, mul_neg, neg_div_neg_eq]

theorem coneKernel_even {k m : ℕ} (hk : 0 < k) (hm : m ≤ k + 1) :
    coneKernel k (k+1-m) = coneKernel k m := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [coneKernel_formula, coneKernel_formula, Nat.cast_sub hm, Nat.cast_add, Nat.cast_one,
    show 2 * ((k : ℝ) + 1 - m) * (π / k) - π / k =
      2 * π - (2 * m * (π / k) - π / k) by field_simp; ring,
    Real.cos_two_pi_sub]

theorem coneKernel_difference (k m : ℕ) :
    coneKernel k 0 - coneKernel k m =
    Real.sin ((m : ℝ) * (π / k)) * Real.sin (((m : ℝ) - 1) * (π / k)) /
      Real.sin (π / k) := by
  rw [coneKernel_formula, coneKernel_formula, Nat.cast_zero, mul_zero, zero_mul,
    zero_sub, Real.cos_neg, ← sub_div, Real.cos_sub_cos,
    show (π / k + (2 * m * (π / k) - π / k)) / 2 = (m : ℝ) * (π / k) by ring,
    show (π / k - (2 * m * (π / k) - π / k)) / 2 =
      -(((m : ℝ) - 1) * (π / k)) by ring, Real.sin_neg]
  ring

theorem gap_sin_pos {k : ℕ} (hk : 1 < k) :
    0 < Real.sin (π / k) := by
  have hk' : 1 < (k : ℝ) := by exact_mod_cast hk
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos hk')

theorem coneKernel_le {k m : ℕ} (hk : 1 < k) (hm : 1 ≤ m) (hmk : m ≤ k) :
    coneKernel k m ≤ coneKernel k 0 := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hmk' : (m : ℝ) ≤ k := by exact_mod_cast hmk
  have hp := div_pos Real.pi_pos hk'
  have he : (k : ℝ) * (π / k) = π := mul_div_cancel₀ _ hk'.ne'
  have h₁ : 0 ≤ ((m : ℝ) - 1) * (π / k) :=
    mul_nonneg (sub_nonneg.mpr hm') hp.le
  have h₂ : ((m : ℝ) - 1) * (π / k) ≤ m * (π / k) :=
    mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hp.le
  have h₃ : (m : ℝ) * (π / k) ≤ π :=
    (mul_le_mul_of_nonneg_right hmk' hp.le).trans_eq he
  rw [← sub_nonneg, coneKernel_difference]
  exact div_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (h₁.trans h₂) h₃)
    (Real.sin_nonneg_of_nonneg_of_le_pi h₁ (h₂.trans h₃))) (gap_sin_pos hk).le

theorem coneKernel_lt {k m : ℕ} (hm : 1 < m) (hmk : m < k) :
    coneKernel k m < coneKernel k 0 := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hm' : 1 < (m : ℝ) := by exact_mod_cast hm
  have hmk' : (m : ℝ) < k := by exact_mod_cast hmk
  have hp := div_pos Real.pi_pos hk'
  have he : (k : ℝ) * (π / k) = π := mul_div_cancel₀ _ hk'.ne'
  have h₁ : 0 < ((m : ℝ) - 1) * (π / k) :=
    mul_pos (sub_pos.mpr hm') hp
  have h₂ : ((m : ℝ) - 1) * (π / k) ≤ m * (π / k) :=
    mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hp.le
  have h₃ : (m : ℝ) * (π / k) < π :=
    (mul_lt_mul_of_pos_right hmk' hp).trans_eq he
  rw [← sub_pos, coneKernel_difference]
  exact div_pos (mul_pos (Real.sin_pos_of_pos_of_lt_pi (h₁.trans_le h₂) h₃)
    (Real.sin_pos_of_pos_of_lt_pi h₁ (h₂.trans_lt h₃))) (gap_sin_pos (hm.trans hmk))

theorem pair_energy {k m : ℕ} (hk : 0 < k) (hm : m ≤ k + 1) (n : ℕ) :
    chargeEnergy k m n 1 (-1) 0 = -2 * (coneKernel k 0 - coneKernel k m) := by
  have h (d : ℕ) : (rayKernel k d).re = coneKernel k d := by
    simp only [rayKernel, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  simp [chargeEnergy, h, coneKernel_even hk hm]
  ring

/-- The two extreme values `m = 1` and `m = k` require only the weak
inequality for the kernel. -/
theorem distinct_of_pair_energy {k m : ℕ} (hk : 1 < k) (hm : 1 ≤ m) (hmk : m ≤ k)
    {x y : ℂ}
    (henergy : ∀ u v : ℂ, u + v = 0 → u * x + v * y = 0 → v ≠ 0 →
      0 < chargeEnergy k m 0 u v 0) : x ≠ y := by
  intro h
  have hp := henergy 1 (-1) (by simp) (by simp [h]) (by simp)
  rw [pair_energy (by omega) (by omega)] at hp
  linarith [coneKernel_le hk hm hmk]

/-- Three integral gaps partitioning the moving-tip cone include one which
is strictly between 1 and k. -/
theorem some_strict_gap {k m n p : ℕ} (hk : 3 ≤ k)
    (hm : 0 < m) (hn : 0 < n) (hp : 0 < p) (hs : m+n+p = k+1) :
    (1 < m ∧ m < k) ∨ (1 < n ∧ n < k) ∨ (1 < p ∧ p < k) := by omega

/-- A single bound for all triples with a strict first gap. The energy
hypothesis is the three-charge specialization, with no ratio bound assumed. -/
theorem uniform_ratio_bound (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ m n : ℕ, 1 < m → m < k → n ≤ k →
      ∀ x y z : ℂ, y ≠ x → z ≠ x →
      (∀ u v w : ℂ, u + v + w = 0 → u * x + v * y + w * z = 0 → v ≠ 0 →
        0 < chargeEnergy k m n u v w) →
      ‖(z - x) / (y - x)‖ ≤ B := by
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ m n : Fin (k+1), 1 < m.val → m.val < k →
      chargeEnergy k m.val n.val (1-t) (-1) t < 0 := by
    refine eventually_all.mpr fun m => eventually_all.mpr fun n => ?_
    by_cases hm : 1 < m.val ∧ m.val < k
    · have hc : Continuous (fun t : ℂ => chargeEnergy k m.val n.val (1-t) (-1) t) := by
        unfold chargeEnergy
        fun_prop
      have hneg : chargeEnergy k m.val n.val (1-0) (-1) 0 < 0 := by
        rw [sub_zero, pair_energy (by omega) (by omega)]
        exact mul_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr (coneKernel_lt hm.1 hm.2))
      exact (hc.continuousAt.eventually (gt_mem_nhds hneg)).mono fun _ h _ _ => h
    · exact Eventually.of_forall fun _ h₁ h₂ => (hm ⟨h₁, h₂⟩).elim
  obtain ⟨ε, hε, hδ⟩ := Metric.eventually_nhds_iff.mp hsmall
  refine ⟨ε⁻¹, inv_pos.mpr hε, ?_⟩
  intro m n hm hmk hn x y z hy hz henergy
  by_contra! hb
  let t := ((z - x) / (y - x))⁻¹
  have ht : dist t 0 < ε := by
    dsimp [t]
    rw [dist_zero_right, norm_inv]
    exact inv_lt_of_inv_lt₀ hε hb
  have hneg := hδ ht (⟨m, by omega⟩ : Fin (k+1)) (⟨n, by omega⟩ : Fin (k+1)) hm hmk
  have hpos : 0 < chargeEnergy k m n (1-t) (-1) t := by
    apply henergy
    · ring
    · dsimp [t]
      rw [inv_div]
      have hne := sub_ne_zero.mpr hz
      field_simp
      ring
    · simp
  exact hneg.not_ge hpos.le

end HeunSpectralTrees.Geometry
