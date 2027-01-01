module

public import HeunSpectralTrees.LowContact.StockWeights

@[expose] public section

/-! # Pointwise identification of the two beta integrands -/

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

namespace StockPair
variable (p : StockPair b i q j l a c F)
include p

theorem prefix_eq (hu : u=j ∨ u=l) (ht : t ∈ core) (hs : s ∈ core)
    (h₁ : s*taken b i q u = taken b i q j*t) (h₂ : x*taken b i q u = taken b i q j) :
    (x:ℂ)*body b i q u s =
      turn (5*a/4) * LowContact.opening 4 (taken b i q j) (taken b i q l) F t := by
  have hj := taken_pos b i q j
  have hv : Phase (site b i q u) a := hu.elim (fun h => h.symm ▸ p.before)
    (fun h => h.symm ▸ p.beyond)
  have hw : bearing b i q u = a := hu.elim (fun h => h.symm ▸ p.initial)
    (fun h => h.symm ▸ p.final)
  have h₃ := h₁.trans_lt (mul_lt_of_lt_one_right hj ht.2)
  rw [body,hw,weighted_site hv hs.1,p.product u hu s hs,
    before_stock p.good hv p.before h₃,before_stock p.good hv p.beyond (h₃.trans p.ordered),
    opening_eq hj ht,h₁]
  simp only [Complex.ofReal_mul]
  have e := congrArg Complex.ofReal h₂
  rw [Complex.ofReal_mul] at e
  linear_combination (turn (5*a/4) * ↑((taken b i q j*t)^((4:ℝ)⁻¹)) *
    ↑((1-taken b i q j*t/taken b i q j)^(-((4:ℝ)⁻¹))) *
    ↑((1-taken b i q j*t/taken b i q l)^(-((4:ℝ)⁻¹))) * F (taken b i q j*t)) * e

end StockPair

theorem StockPair.second_eq (p : StockPair b i q j l a c F)
    (ht : t ∈ core) (hs : s ∈ core)
    (h₁ : s*taken b i q l = taken b i q j+(taken b i q l-taken b i q j)*t)
    (h₂ : x*taken b i q l = taken b i q l-taken b i q j) :
    (x:ℂ)*body b i q l s = turn (5*a/4) *
      LowContact.second 4 (taken b i q j) (taken b i q l) c F t := by
  have hj := taken_pos b i q j
  have hl := taken_pos b i q l
  have h₃ : taken b i q j < s*taken b i q l :=
    (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr p.ordered) ht.1)).trans_eq h₁.symm
  have h₄ := mul_lt_of_lt_one_left hl hs.2
  rw [body,p.final,weighted_site p.beyond hs.1,p.product l (.inr rfl) s hs,
    after_stock p.beyond p.before h₃ p.sign p.edge,before_stock p.good p.beyond p.beyond h₄,
    LowContact.second_eq hj p.ordered ht,h₁]
  simp only [Complex.ofReal_mul]
  have e := congrArg Complex.ofReal h₂
  rw [Complex.ofReal_mul] at e
  set r := taken b i q j + (taken b i q l-taken b i q j)*t
  linear_combination (turn (5*a/4) * ↑(r^((4:ℝ)⁻¹)) *
    ↑((r/taken b i q j-1)^(-((4:ℝ)⁻¹))) *
    ↑((1-r/taken b i q l)^(-((4:ℝ)⁻¹))) * turn (c/4) * F r) * e

end Broken
end HeunSpectralTrees.LowContact.Motion
