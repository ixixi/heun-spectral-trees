module

public import HeunSpectralTrees.Main.FluxPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The angular gap in turns and its change under reversal -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Periods Complex Filter Set Transfer Selection Polynomial
open scoped Topology Real

variable {k : ℕ} {Q : ℂ[X]} {t v : ℂ} {γ δ : ℝ → ℂ}

def rayGap (γ δ : ℝ → ℂ) : ℝ :=
  gapAngle (terminalDirection δ) (terminalDirection γ) / (2*π)

theorem OrientedPair.gap (h : OrientedPair k Q t v γ δ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) :
    rayGap γ δ ∈ Ioo (0:ℝ) 1 ∧
    phase (2*π*rayGap γ δ) = terminalDirection γ / terminalDirection δ := by
  have hn := (h.left.terminal_directions hk hd hQ hm).1
  have hp := (h.right.terminal_directions hk hd hQ hm).1
  have hx := gapAngle_bounds hp hn (fun e ↦ h.ne (h.left.eq_of_terminal h.right hk hd hQ hm e.symm))
  have hh : 0 < 2*π := by positivity
  refine ⟨⟨div_pos hx.1 hh, (div_lt_one hh).mpr hx.2⟩,?_⟩
  rw [rayGap,mul_div_cancel₀ _ hh.ne',gapAngle_phase hp hn]

theorem OrientedPair.reversed (h : OrientedPair k Q t v γ δ) :
    OrientedPair k Q t (-v) δ γ := by
  refine ⟨h.regular,h.right,h.left,fun η hη ↦ (h.exhaust _ hη).symm,?_⟩
  rw [← neg_sub,neg_div,neg_mul_neg]
  exact h.negative

theorem gap_eq {a b : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (h : phase (2*π*a) = phase (2*π*b)) : a = b := by
  have hp : 0 < 2*π := by positivity
  have hh (x : ℝ) (hx : x ∈ Ioo 0 1) : 2*π*x ∈ Ioo 0 (2*π) :=
    ⟨mul_pos hp hx.1,by simpa using mul_lt_mul_of_pos_left hx.2 hp⟩
  exact mul_left_cancel₀ hp.ne' (phase_inj_of_Ioo (hh _ ha) (hh _ hb) h)

theorem OrientedPair.gap_reverse (h : OrientedPair k Q t v γ δ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) :
    rayGap δ γ = 1 - rayGap γ δ := by
  obtain ⟨ha,h₁⟩ := h.gap hk hd hQ hm
  obtain ⟨hb,h₂⟩ := h.reversed.gap hk hd hQ hm
  refine gap_eq hb ⟨sub_pos.mpr ha.2, sub_lt_self _ ha.1⟩ ?_
  have he : phase (2*π) = 1 := by simp [phase]
  rw [h₂,mul_sub,mul_one,phase_sub,he,h₁,one_div,inv_div]

end HeunSpectralTrees.Planar
