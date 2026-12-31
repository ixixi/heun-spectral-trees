module

public import HeunSpectralTrees.Selection.SectorProjection
import Mathlib.Tactic.Linarith

/-!
# Limiting angular displacement as a function of the direction at infinity
-/

@[expose] public noncomputable section

open Polynomial Filter Topology Set
open scoped Real
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t z b v : ℂ} {γ : ℝ → ℂ}

def cutAngle (b v : ℂ) : ℝ := (b / (-v)).arg

theorem cutAngle_spec (hb : ‖b‖ = 1) (hv : ‖v‖ = 1) (hne : v ≠ b) :
    b / (-v) ∈ Complex.slitPlane ∧ cutAngle b v ∈ Ioo (-π) π ∧
      phase (cutAngle b v) = b / (-v) := by
  have hn : ‖b / (-v)‖ = 1 := by rw [norm_div,norm_neg,hb,hv,div_one]
  have h₀ : b / (-v) ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  have he : phase (cutAngle b v) = b / (-v) := by
    rw [cutAngle,phase_arg h₀,unitDirection,hn,Complex.ofReal_one,div_one]
  have hπ : cutAngle b v ≠ π := by
    intro h
    rw [h,phase_pi,eq_div_iff (neg_ne_zero.mpr (norm_ne_zero_iff.mp
      (show ‖v‖ ≠ 0 by rw [hv]; exact one_ne_zero))),neg_one_mul,neg_neg] at he
    exact hne he
  exact ⟨Complex.mem_slitPlane_iff_arg.mpr ⟨hπ,h₀⟩,
    ⟨Complex.neg_pi_lt_arg _,(Complex.arg_le_pi _).lt_of_ne hπ⟩,he⟩

theorem turnValue_tendsto (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    {f : ℝ → ℂ} (hf : Tendsto (fun r ↦ f r / (Real.exp r:ℂ)) atTop (𝓝 z))
    (hz : z ≠ 0) (hne : unitDirection z ≠ terminalDirection γ)
    (havoid : ∀ᶠ r in atTop, f r ∉ range γ) :
    Tendsto (fun r ↦ turnValue γ (f r)) atTop
      (𝓝 (cutAngle (terminalDirection γ) (unitDirection z))) := by
  obtain ⟨hsl,_,_⟩ := cutAngle_spec (hγ.terminal_directions hk hd hQ hm).1
    (direction_norm_one hz) hne
  have he : Tendsto (fun s : ℝ ↦ t / (Real.exp s:ℂ)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.tendsto_exp_atTop.const_div_atTop _
  have hs : Tendsto (fun r ↦ unitDirection (t-f r)) atTop (𝓝 (-unitDirection z)) := by
    rw [← unitDirection_neg]
    apply unitDirection_atTop _ (neg_ne_zero.mpr hz)
    simpa only [sub_div,zero_sub] using he.sub hf
  have hdv := tendsto_const_nhds (x := terminalDirection γ) |>.div hs (neg_ne_zero.mpr
    (norm_ne_zero_iff.mp (by rw [direction_norm_one hz]; exact one_ne_zero)))
  have hn : terminalDirection γ / -unitDirection z ≠ -1 := by
    intro h
    rw [h] at hsl
    simp [Complex.mem_slitPlane_iff] at hsl
    exact zero_le_one.not_gt hsl
  refine ((Complex.continuousAt_arg hsl).tendsto.comp hdv).congr' ?_
  filter_upwards [distant_half_plane hγ hk hd hQ hm hf hz hne,havoid,
    hdv.eventually (eventually_ne_nhds hn)] with r hr h₁ h₂
  obtain ⟨a,ha⟩ := hr
  exact (turnValue_arg hγ hk hd hQ hm h₁ ha h₂).symm

end HeunSpectralTrees.Selection
