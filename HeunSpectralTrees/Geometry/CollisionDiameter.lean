module

public import HeunSpectralTrees.Geometry.Disk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scale of a disk containing both the moving mark and a root -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric MeasureTheory
open scoped Topology

variable {k m : ℕ} {Q P : Polynomial ℂ} {t ξ : ℂ} {p r B : ℝ}

def collisionExponent (k m : ℕ) : ℝ := 1 + (1/(k:ℝ)) - m*(1/(k:ℝ))

theorem collisionExponent_pos (hk : 0 < k) (hm : m < k) : 0 < collisionExponent k m := by
  unfold collisionExponent
  linarith [chord_exponent_pos hk hm,show 0 < 1/(k:ℝ) by positivity]

theorem power_chord_bound (hr : 0 < r) (hB : 0 < B) (hp : -1 < p) (hp' : p ≤ 0)
    (hd : ∀ z, ‖z-ξ‖ < r → density k Q t z ≤ B * ‖z-ξ‖ ^ p)
    (w : ℂ) (hw : ‖w-ξ‖ ≤ r) :
    distanceTo k Q t ξ {w} ≤ B * (2 * r ^ (p+1) / (p+1)) := by
  by_cases heq : w = ξ
  · subst w
    rw [distanceTo_self]
    have h : 0 < p+1 := by linarith
    positivity
  let L := ‖w-ξ‖
  let v := (w-ξ)/(L:ℂ)
  have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL,div_self hL.ne']
  have hfin : ξ + (L:ℂ)*v = w := by
    unfold v
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hL.ne')]
    ring
  let σ := fun x : ℝ => ξ + (x:ℂ)*v
  have hσ : Continuous σ := by unfold σ; fun_prop
  have hf : Measurable (fun x => density k Q t (σ x)) := by
    have hq : Measurable (fun x => Q.eval (σ x)) := (Q.continuous.comp hσ).measurable
    unfold density
    fun_prop
  have hle (x : ℝ) (hx : x ∈ Ioo 0 L) :
      density k Q t (σ x) ≤ B * ‖σ x - ξ‖ ^ p := by
    apply hd
    simp only [σ,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hx.1,hv,mul_one]
    exact hx.2.trans_le hw
  obtain ⟨hi,hint⟩ := single_chord_bound ξ v ξ hv hL.le hp hp'
  obtain ⟨hi',hle'⟩ := interval_comparison hL.le hf
    (fun x => density_nonneg k Q t (σ x)) (hi.const_mul B) hle
  rw [intervalIntegral.integral_const_mul] at hle'
  have hbound := distanceTo_le_chord k Q t ξ v hv hL.le hi'
  rw [hfin] at hbound
  apply (hbound.trans hle').trans
  apply mul_le_mul_of_nonneg_left _ hB.le
  refine hint.trans ?_
  have h : 0 ≤ p+1 := by linarith
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL.le hw h) zero_le_two) h

theorem collision_radius_bound (hk : 0 < k) (hm : m < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0) :
    ∃ C > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t, ‖t-ξ‖ ≤ r → ∀ w, ‖w-ξ‖ ≤ r →
      distanceTo k Q t ξ {w} ≤ C * r ^ collisionExponent k m := by
  let a := 1/(k:ℝ)
  let p := -((m:ℝ)*a)
  let c := ‖P.eval ξ‖^a / 2
  have ha : 0 < a := by unfold a; positivity
  have hc : 0 < c := half_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hp) _)
  have hpow : 0 < p+1 := chord_exponent_pos hk hm
  have h₁ : Continuous (fun z => ‖P.eval z‖^a) :=
    P.continuous.norm.rpow_const fun _ => Or.inr ha.le
  have h₂ : c < ‖P.eval ξ‖^a := half_lt_self (Real.rpow_pos_of_pos (norm_pos_iff.mpr hp) _)
  obtain ⟨ρ,hρ,h₃⟩ := Metric.eventually_nhds_iff.mp
    ((h₁.tendsto ξ).eventually (lt_mem_nhds h₂))
  refine ⟨(2:ℝ)^a/c * (2/(p+1)),by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr t ht w hw
  let B := (2*r)^a/c
  have hB : 0 < B := div_pos (Real.rpow_pos_of_pos (mul_pos zero_lt_two hr.1) _) hc
  have hd (z : ℂ) (hz : ‖z-ξ‖ < r) : density k Q t z ≤ B * ‖z-ξ‖ ^ p := by
    rw [density_at_factor h]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
    have h₄ : ‖z-t‖ ≤ 2*r := by
      have h₄ := norm_sub_triangle z ξ t
      rw [norm_sub_rev ξ t] at h₄
      linarith
    have h₅ : c < ‖P.eval z‖^a := h₃ (by rw [dist_eq_norm]; exact hz.trans hr.2)
    exact div_le_div₀ (Real.rpow_nonneg (by linarith [hr.1]) _)
      (Real.rpow_le_rpow (norm_nonneg _) h₄ ha.le) hc h₅.le
  apply (power_chord_bound hr.1 hB (by linarith : -1 < p)
    (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) ha.le)) hd w hw).trans_eq
  unfold B
  rw [Real.mul_rpow zero_le_two hr.1.le,show collisionExponent k m = a+(p+1) by
    unfold collisionExponent a p; ring,Real.rpow_add hr.1 a (p+1)]
  ring

theorem collision_diameter (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hM : ∀ z, Q.rootMultiplicity z < k) (hm : m < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0) :
    ∃ C > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t, ‖t-ξ‖ ≤ r →
      ∀ x y, ‖x-ξ‖ ≤ r → ‖y-ξ‖ ≤ r →
        distanceTo k Q t x {y} ≤ C * r ^ collisionExponent k m := by
  obtain ⟨C,hC,hh⟩ := collision_radius_bound hk hm h hp
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hh] with r hr t ht x y hx hy
  have h₁ := distanceTo_triangle hk hd hM t x ξ y
  rw [distanceTo_symm k Q t x ξ] at h₁
  linarith [hr _ ht x hx,hr _ ht y hy]

end HeunSpectralTrees.Geometry
