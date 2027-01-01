module

public import HeunSpectralTrees.LowContact.StockFormula

@[expose] public section

/-! # Cutting a normalized integral at the first tip -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low.Five
open scoped ComplexConjugate
variable {b : Bool} {i j l u : Pole} {q : Pole → ℂ} {s t a c x R A B : ℝ} {F : ℝ → ℂ}

theorem cut_after {d : ℝ} {f g : ℝ → ℂ} (hd : d < 1)
    (he : ∀ t ∈ core, (↑(1-d):ℂ)*f (d+(1-d)*t) = g t) :
    (∫ t in Ioo d 1, f t) = ∫ t in core, g t := by
  have h := intervalIntegral.smul_integral_comp_add_mul (a := (0:ℝ)) (b := 1) f (1-d) d
  rw [mul_zero,add_zero,mul_one,show d+(1-d)=1 by ring,Complex.real_smul,
    intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le hd.le,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at h
  rw [← h,← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo he

namespace StockPair
variable (p : StockPair b i q j l a c F)
include p

theorem first_value :
    value b i q j = turn (5*a/4)*prefixW 4 (taken b i q j) (taken b i q l) F := by
  rw [value,prefixW,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  simpa only [Complex.ofReal_one,one_mul] using p.prefix_eq (u := j) (.inl rfl) ht ht
    (mul_comm _ _) (one_mul _)
end StockPair

theorem StockPair.last_value (p : StockPair b i q j l a c F) :
    value b i q l = turn (5*a/4)*(prefixW 4 (taken b i q j) (taken b i q l) F+
      tailW 4 (taken b i q j) (taken b i q l) c F) := by
  let d := taken b i q j / taken b i q l
  have hl := taken_pos b i q l
  have hd : d ∈ core := ⟨div_pos (taken_pos _ _ _ _) hl,(div_lt_one hl).mpr p.ordered⟩
  have h₁ : d*taken b i q l = taken b i q j := div_mul_cancel₀ _ hl.ne'
  have h₂ : (1-d)*taken b i q l = taken b i q l-taken b i q j := by rw [sub_mul,one_mul,h₁]
  rw [value,cut_add hd (body_integrable p.good b i l),mul_add,prefixW,tailW,
    ← integral_const_mul,← integral_const_mul]
  congr 1
  · apply cut_scaled hd.1
    intro t ht
    exact p.prefix_eq (.inr rfl) ht ⟨mul_pos hd.1 ht.1,
      (mul_le_of_le_one_left ht.1.le hd.2.le).trans_lt ht.2⟩
      (by rw [mul_right_comm,h₁]) h₁
  apply cut_after hd.2
  intro t ht
  have hs := sub_pos.mpr hd.2
  exact p.second_eq ht ⟨add_pos hd.1 (mul_pos hs ht.1),by
    linarith [mul_lt_of_lt_one_right hs ht.2]⟩
    (by rw [add_mul,h₁,mul_right_comm,h₂]) h₂

end Broken
end HeunSpectralTrees.LowContact.Motion
