module

public import HeunSpectralTrees.Finite.HighSinc
public import HeunSpectralTrees.Finite.BoxOrder

@[expose] public section

/-! # Lower bound for the target throughout an order range -/

namespace HeunSpectralTrees.Finite.High

noncomputable section

def piLower : ℝ := 31415926535/10000000000
def piUpper : ℝ := 31415926536/10000000000

def argument (k : ℕ) := Real.pi/((k:ℝ)+1)
def argumentUpper (k : ℕ) := piUpper/((k:ℝ)+1)

def target (k : ℕ) :=
  ((k:ℝ)+1)*(Real.sin (argument k)/argument k)*Real.sin (2*argument k)

def targetLower (k : ℕ) := 2*piLower*sincLower (argumentUpper k)*sincLower (2*argumentUpper k)

theorem pi_bounds : piLower ≤ Real.pi ∧ Real.pi ≤ piUpper := by
  exact ⟨le_trans (by unfold piLower; norm_num) Real.pi_gt_d20.le,
    Real.pi_lt_d20.le.trans (by unfold piUpper; norm_num)⟩

theorem sincLower_nonneg {x : ℝ} (h : 0 ≤ x) (hu : x ≤ 2) : 0 ≤ sincLower x := by
  have he : x^2 ≤ 4 := by nlinarith
  have hf : 0 ≤ 1/120-x^2/5040 := by linarith
  unfold sincLower
  linarith only [he,mul_nonneg (show 0 ≤ x^4 by positivity) hf]

theorem sincLower_anti {x y : ℝ} (h : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2) :
    sincLower y ≤ sincLower x := by
  have h1 : 0 ≤ 1/6-(x^2+y^2)/120 := by nlinarith
  have h2 := pow_le_pow_left₀ h hxy 2
  have h6 := pow_le_pow_left₀ h hxy 6
  unfold sincLower
  linarith only [mul_nonneg (sub_nonneg.mpr h2) h1,h6]

theorem argument_pos (k : ℕ) : 0 < argument k := div_pos Real.pi_pos (by positivity)

theorem argument_bound {m k : ℕ} (hk : m ≤ k) : argument k ≤ argumentUpper m := by
  have hmk : (m:ℝ) ≤ k := by exact_mod_cast hk
  exact (div_le_div_of_nonneg_right pi_bounds.2 (by positivity : 0 ≤ (k:ℝ)+1)).trans
    (div_le_div_of_nonneg_left (by unfold piUpper; norm_num) (by positivity) (by linarith))

theorem argumentUpper_bound {m : ℕ} (hm : 5 ≤ m) : argumentUpper m ≤ 1 := by
  have hm' : (5:ℝ) ≤ m := by exact_mod_cast hm
  rw [argumentUpper,div_le_iff₀ (by positivity)]
  unfold piUpper
  linarith

theorem target_identity (k : ℕ) : target k = 2*Real.pi*(Real.sin (argument k)/argument k)*
    (Real.sin (2*argument k)/(2*argument k)) := by
  have hp := Real.pi_pos
  unfold target argument
  field_simp

theorem target_lower {m k : ℕ} (hm : 5 ≤ m) (hk : m ≤ k) : targetLower m ≤ target k := by
  have hx := argument_pos k
  have hy := argument_bound hk
  have hu := argumentUpper_bound hm
  have h2 := mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 2)
  have hp := hx.trans_le hy
  have hs := (sincLower_anti hx.le hy (by linarith)).trans (sinc_lower hx)
  have hs' := (sincLower_anti (by positivity) h2 (by linarith)).trans
    (sinc_lower (by positivity))
  have ha := sincLower_nonneg hp.le (by linarith)
  have hb : 0 ≤ sincLower (2*argumentUpper m) := sincLower_nonneg (by positivity) (by linarith)
  have hpi := Real.pi_pos
  rw [target_identity]
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left pi_bounds.1 (by norm_num))
    hs ha (by positivity)) hs' hb (mul_nonneg (by positivity) (ha.trans hs))

end
end HeunSpectralTrees.Finite.High
