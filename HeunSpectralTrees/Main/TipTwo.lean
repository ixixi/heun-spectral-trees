module

public import HeunSpectralTrees.Main.TipMidpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Detecting the two-angle directions, including an antipodal pair -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Complex Filter Set Polynomial
open scoped Topology Real
variable {k d : ℕ} {Q : ℂ[X]} {ξ v : ℂ}
    {Γ : Fin d ≃ LocalRay k Q ξ} {α β : ℕ → ℝ}
    {γ δ : ℝ → ℂ} {a b : ℝ}

theorem TipOrder.two_signed (h : TipOrder k Q ξ d Γ α β)
    (hγ : TipNearest k Q ξ v γ (-a)) (hδ : TipNearest k Q ξ v δ a) (ha : 0 < a) :
    ∃ i : Fin d, v = phase (tipMiddle α i) ∧ a = tipRadius α i := by
  obtain ⟨i,hi⟩ := Γ.surjective ⟨γ,hγ.1⟩
  let l := liftedAngle d α i.val
  let r := liftedAngle d α (i.val+1)
  have h₁ : 0 < r-l := sub_pos.mpr (h.departures.step_bounds i).2.1
  have h₂ : phase l = v * phase (-a) := by
    rw [show phase l = initialDirection ξ (Γ i).val from h.initial i,hi]
    exact hγ.2.2.1
  have hv : v = phase (l+a) := by rw [phase_add,h₂,mul_assoc,← phase_add]; simp [phase]
  have h₃ : phase (l+2*a) = initialDirection ξ δ := by
    rw [hδ.2.2.1,hv,← phase_add]
    ring_nf
  have hle : 2*a ≤ r-l := by
    by_contra! hn
    have hab : r-(l+a) ∈ Icc (-π) π := by
      have h₄ := hδ.2.1.2
      constructor <;> linarith
    have h₅ : initialDirection ξ (Γ (nextFin i)).val = v * phase (r-(l+a)) := by
      rw [hv,← phase_add,show l+a+(r-(l+a)) = r by ring]
      exact (h.initial_next i).symm
    have h₆ := hδ.2.2.2 _ (Γ (nextFin i)).property _ hab h₅
    rw [abs_of_pos ha] at h₆
    exact h₆.not_gt (abs_lt.mpr ⟨by linarith,by linarith⟩)
  have hge : r-l ≤ 2*a := by
    by_contra! hn
    exact h.no_inside i (u := l+2*a)
      ⟨show l < _ by linarith,show _ < r by linarith⟩ hδ.1 h₃
  have hleft : tipMiddle α i - tipRadius α i = l := tip_left_eq _ _
  have hright : tipMiddle α i + tipRadius α i = r := tip_right_eq _ _
  exact ⟨i,hv.trans (congrArg phase (by linarith)),by linarith⟩

theorem TipOrder.two_nearest (h : TipOrder k Q ξ d Γ α β)
    (hγ : TipNearest k Q ξ v γ a) (hδ : TipNearest k Q ξ v δ b) (hne : a ≠ b) :
    ∃ i : Fin d, v = phase (tipMiddle α i) ∧ |a| = tipRadius α i := by
  have he := (abs_eq_abs.mp (hγ.abs_eq hδ)).resolve_left hne
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · have hb : 0 < b := by linarith
    rw [he,abs_neg,abs_of_pos hb]
    exact h.two_signed (he ▸ hγ) hδ hb
  · have ha : 0 < a := by linarith
    have he' : b = -a := by linarith
    rw [abs_of_pos ha]
    exact h.two_signed (he' ▸ hδ) hγ ha

end HeunSpectralTrees.Planar
