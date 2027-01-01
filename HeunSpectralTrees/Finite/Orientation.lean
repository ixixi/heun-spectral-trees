module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Basic

@[expose] public section

/-! # Common factors, cyclic indexing and the two exchanges -/

namespace HeunSpectralTrees.Finite

open scoped ComplexConjugate

theorem cyclic_next {k : ℕ} (hk : 0 < k) (j : Fin (k+1)) :
    (j+1).val = (j.val+1) % (k+1) := by
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < k+1 by omega)]

theorem factor_cross (a x y : ℂ) :
    (conj (a*x) * (a*y)).im = Complex.normSq a * (conj x * y).im := by
  rw [map_mul, show conj a * conj x * (a*y) = conj a*a*(conj x*y) by ring,
    ← Complex.normSq_eq_conj_mul_self]
  simp [Complex.mul_im]

theorem factor_orientation {a : ℂ} (ha : a ≠ 0) (x y : ℂ) :
    (conj (a*x) * (a*y)).im < 0 ↔ (conj x * y).im < 0 := by
  rw [factor_cross]
  simpa using (mul_lt_mul_iff_right₀ (b := (conj x * y).im) (c := 0)
    (Complex.normSq_pos.mpr ha))

theorem seam_adjacent {k : ℕ} (hk : 1 < k)
    (S I : Fin (k+1) → ℂ)
    (hs : ∀ j, S (j+1)-S j = -2 * Complex.I * (Real.sin (Real.pi / k) : ℂ) * I j)
    (j : Fin (k+1)) :
    (conj (S (j+1)-S j) * (S (j+1+1)-S (j+1))).im < 0 ↔
      (conj (I j) * I (j+1)).im < 0 := by
  have hk' : (1 : ℝ) < k := by exact_mod_cast hk
  have hπ : 0 < Real.pi / k := by positivity
  have hπ' : Real.pi / k < Real.pi := div_lt_self Real.pi_pos hk'
  have hsin := Real.sin_pos_of_pos_of_lt_pi hπ hπ'
  rw [hs, hs]
  exact factor_orientation
    (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hsin.ne')) _ _

namespace Low

def forward (a v w : ℂ) := (a*w, v+(1-a)*w)
noncomputable def backward (a v w : ℂ) := ((1-a⁻¹)*v+w, a⁻¹*v)

theorem exchange_sum (a v w : ℂ) :
    (forward a v w).1 + (forward a v w).2 = v+w ∧
    (backward a v w).1 + (backward a v w).2 = v+w := by
  simp only [forward, backward]
  constructor <;> ring

theorem inverse_exchange {a : ℂ} (ha : a ≠ 0) (v w : ℂ) :
    forward a (backward a v w).1 (backward a v w).2 = (v,w) ∧
    backward a (forward a v w).1 (forward a v w).2 = (v,w) := by
  simp only [forward, backward, Prod.mk.injEq]
  constructor <;> constructor <;> field_simp <;> ring

theorem exchange_area {s : ℂ} (hs : conj s * s = 1) (v w : ℂ) :
    (s * conj (forward (s^2) v w).1 * (forward (s^2) v w).2).re = (s * conj v * w).re := by
  have hsq : s * conj s ^ 2 = conj s := by
    rw [pow_two, ← mul_assoc, mul_comm s, hs, one_mul]
  have h : s * conj (forward (s^2) v w).1 * (forward (s^2) v w).2 =
      conj (s * conj v * w) + conj (s * conj w * w) - s * conj w * w := by
    simp only [forward, map_mul, map_pow, starRingEnd_self_apply]
    rw [← mul_assoc s, hsq]
    rw [show conj s * conj w * (v+(1-s^2)*w) =
      conj s*v*conj w + conj s*w*conj w - (conj s*s)*s*conj w*w by ring, hs]
    ring
  rw [h, Complex.sub_re, Complex.add_re, Complex.conj_re, Complex.conj_re]
  ring

end Low

end HeunSpectralTrees.Finite
