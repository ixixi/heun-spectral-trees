module

public import HeunSpectralTrees.Geometry.ProjectChord
public import HeunSpectralTrees.Geometry.TipCount
import Mathlib.Tactic.Linarith

/-! # Angular displacement on arcs with a monotone projection -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial Filter Set Geometry
open scoped Topology Real ComplexConjugate

variable {k : ℕ} {Q : ℂ[X]} {t w a : ℂ} {γ : ℝ → ℂ} {A : ℝ → ℝ} {x y : ℝ}

theorem projected_half_turn {r s : ℝ}
    (hp : (a * γ r).re < (a * γ s).re)
    (hw : w ∉ range γ)
    (he : unitDirection (γ s-w) = -unitDirection (γ r-w)) :
    (a*γ r).re < (a*w).re ∧ (a*w).re < (a*γ s).re := by
  have h₁ := project_norm a (γ r-w)
  have h₂ := project_norm a (γ s-w)
  rw [mul_sub,Complex.sub_re] at h₁
  rw [he,mul_neg,Complex.neg_re,mul_sub,Complex.sub_re] at h₂
  have hr := norm_pos_iff.mpr (sub_ne_zero.mpr (show γ r ≠ w from fun h ↦ hw ⟨_,h⟩))
  have hs := norm_pos_iff.mpr (sub_ne_zero.mpr (show γ s ≠ w from fun h ↦ hw ⟨_,h⟩))
  have h : (a * unitDirection (γ r-w)).re < 0 := by
    by_contra! h
    linarith [mul_nonneg h hr.le,mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) hs.le]
  constructor
  · linarith [mul_neg_of_neg_of_pos h hr]
  · linarith [mul_pos (neg_pos.mpr h) hs]

theorem turn_bound (hm : StrictMonoOn (fun u ↦ (a*γ u).re) (Icc x y))
    (hxy : x ≤ y) (hw : w ∉ range γ) (hc : ContinuousOn A (Icc x y))
    (hf : ∀ u ∈ Icc x y, unitDirection (γ u-w) = phase (A u)) :
    |A y - A x| ≤ 2*π := by
  have hbad (r s : ℝ) (hr : r ∈ Icc x y) (hs : s ∈ Icc x r)
      (he : phase (A s) = -phase (A x)) (he' : phase (A r) = -phase (A s)) : False := by
    have h₀ := left_mem_Icc.mpr hxy
    have h₁ := Icc_subset_Icc le_rfl hr.2 hs
    have h₁' : x < s := hs.1.lt_of_ne (fun h ↦ phase_ne (A x)
      (CharZero.eq_neg_self_iff.mp (by simpa only [← h] using he)))
    have h₂' : s < r := hs.2.lt_of_ne (fun h ↦ phase_ne (A s)
      (CharZero.eq_neg_self_iff.mp (by simpa only [← h] using he')))
    rw [← hf _ h₁,← hf _ h₀] at he
    rw [← hf _ hr,← hf _ h₁] at he'
    exact (projected_half_turn (hm h₀ h₁ h₁') hw he).2.not_ge
      (projected_half_turn (hm h₁ hr h₂') hw he').1.le
  have hπ := Real.pi_pos
  by_contra! h
  rcases lt_abs.mp h with h|h
  · obtain ⟨r,hr,he⟩ := intermediate_value_Icc hxy hc
      (show A x + π + π ∈ Icc (A x) (A y) from ⟨by linarith, by linarith⟩)
    obtain ⟨s,hs,he'⟩ := intermediate_value_Icc hr.1 (hc.mono (Icc_subset_Icc le_rfl hr.2))
      (show A x + π ∈ Icc (A x) (A r) from ⟨by linarith, by linarith⟩)
    apply hbad r s hr hs <;> simp [he,he',phase_add,phase_pi]
  · obtain ⟨r,hr,he⟩ := intermediate_value_Icc' hxy hc
      (show A x + -π + -π ∈ Icc (A y) (A x) from ⟨by linarith, by linarith⟩)
    obtain ⟨s,hs,he'⟩ := intermediate_value_Icc' hr.1 (hc.mono (Icc_subset_Icc le_rfl hr.2))
      (show A x + -π ∈ Icc (A r) (A x) from ⟨by linarith, by linarith⟩)
    apply hbad r s hr hs <;> simp [he,he',phase_add,phase_neg_pi]

end HeunSpectralTrees.Periods
