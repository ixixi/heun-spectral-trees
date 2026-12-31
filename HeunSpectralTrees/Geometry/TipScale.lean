module

public import HeunSpectralTrees.Geometry.Cancellation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scaled coordinates at a cancelled tip -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {t z : ℂ} {γ : ℝ → ℂ} {s : ℝ}

def tipScale (k n : ℕ) (s : ℝ) : ℂ := ((s ^ ((k:ℝ)/n) : ℝ):ℂ)

def tipPosition (k n : ℕ) (t : ℂ) (γ : ℝ → ℂ) (s : ℝ) : ℂ :=
  (γ s-t) / tipScale k n s

def tipRatio (t : ℂ) (γ : ℝ → ℂ) (s : ℝ) : ℂ := departureRatio t γ s / (s:ℂ)

theorem tipScale_ne (k n : ℕ) (hs : 0 < s) : tipScale k n s ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hs _).ne'

theorem tipScale_pow (k : ℕ) (hn : 0 < n) (hs : 0 < s) :
    tipScale k n s ^ n = (s:ℂ)^k := by
  rw [tipScale,← Complex.ofReal_pow,← Complex.ofReal_pow,← Real.rpow_mul_natCast hs.le,
    div_mul_cancel₀ _ (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0),Real.rpow_natCast]

theorem continuous_tipScale (k n : ℕ) : Continuous (tipScale k n) :=
  Complex.continuous_ofReal.comp (continuous_id.rpow_const fun _ => Or.inr (by positivity))

theorem tipScale_zero (hk : 0 < k) (hn : 0 < n) :
    Tendsto (tipScale k n) (𝓝[>] 0) (𝓝 0) := by
  have h := (continuous_tipScale k n).continuousAt.continuousWithinAt
    (x := 0) (s := Ioi 0)
  rw [ContinuousWithinAt,show tipScale k n 0 = 0 by
    simp [tipScale,Real.zero_rpow (by positivity : (k:ℝ)/n ≠ 0)]] at h
  exact h

theorem tipScale_deriv (k n : ℕ) (hs : 0 < s) :
    HasDerivAt (tipScale k n) (((k:ℂ)/n)*tipScale k n s/(s:ℂ)) s := by
  have h := (Real.hasDerivAt_rpow_const (p := (k:ℝ)/n) (Or.inl hs.ne')).ofReal_comp
  rw [Real.rpow_sub_one hs.ne',Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_natCast,Complex.ofReal_div,← mul_div_assoc] at h
  exact h

theorem IsShortestRay.tip_equation (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (h : Q = (X-C t)^m * P)
    (hn : m+n=k+1) (hn₀ : 0 < n) (hs : 0 < s) :
    tipPosition k n t γ s ^ n = tipRatio t γ s ^ k * P.eval (γ s) := by
  have hp : P.eval (γ s) ≠ 0 :=
    right_ne_zero_of_mul ((factor_eval h _).symm.trans_ne (hγ.regular hk hd hm hs).2)
  rw [tipPosition,tipRatio,div_pow,div_pow,tipScale_pow k hn₀ hs,
    hγ.cancel_ratio_pow hk hd hQ hm h hn hs,div_right_comm,div_mul_cancel₀ _ hp]

theorem IsShortestRay.tip_coefficient (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (h : Q = (X-C t)^m * P)
    (hp : P.eval t ≠ 0) (hn : m+n=k+1) (hn₀ : 0 < n) :
    ∃ a : ℂ, a ≠ 0 ∧ a ^ n = ((n:ℂ)/k)^k * P.eval t ∧
      Tendsto (tipPosition k n t γ) (𝓝[>] 0) (𝓝 a) := by
  have hlim := ((hγ.cancel_ratio_limit hk hd hQ hm h hp hn hn₀).pow k).mul
    (P.continuous.continuousAt.tendsto.comp hγ.tendsto_start)
  apply branch_limit hn₀ _ (mul_ne_zero (pow_ne_zero _
    (div_ne_zero (show (n:ℂ) ≠ 0 by exact_mod_cast hn₀.ne')
      (show (k:ℂ) ≠ 0 by exact_mod_cast hk.ne'))) hp)
  · exact hlim.congr' (Eventually.mono self_mem_nhdsWithin fun _ hs =>
      (hγ.tip_equation hk hd hQ hm h hn hn₀ hs).symm)
  · exact (hγ.2.1.sub continuous_const).continuousOn.div
      (continuous_tipScale k n).continuousOn fun _ hs => tipScale_ne k n hs

theorem IsShortestRay.tip_position_deriv (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (n : ℕ) (hs : 0 < s) :
    HasDerivAt (tipPosition k n t γ)
      ((tipPosition k n t γ s / tipRatio t γ s -
        ((k:ℂ)/n) * tipPosition k n t γ s) / (s:ℂ)) s := by
  have h := ((hγ.differentiableAt hk hd hm hs).hasDerivAt.sub_const t).fun_div
    (tipScale_deriv k n hs) (tipScale_ne k n hs)
  convert! h using 1
  have hx := sub_ne_zero.mpr (hγ.regular hk hd hm hs).1
  have hv := hγ.velocity_ne_zero hk hd hQ hm hs
  have hσ := tipScale_ne k n hs
  have hs' := Complex.ofReal_ne_zero.mpr hs.ne'
  unfold tipPosition tipRatio departureRatio
  field_simp

end HeunSpectralTrees.Geometry
