module

public import HeunSpectralTrees.Periods.CylinderHeight
import Mathlib.Tactic.FieldSimp

/-! # Equal arclength and the positive angular lift -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial Filter Set Geometry MeasureTheory Metric Complex Planar
open scoped Topology Real

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {P G : ℂ → ℂ} {r ρ : ℝ} {γ δ : ℝ → ℂ}

def sectorAngle (γ δ : ℝ → ℂ) := gapAngle (terminalDirection γ) (terminalDirection δ)

theorem sectorAngle_info (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ)
    (hne : γ ≠ δ) (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) :
    sectorAngle γ δ ∈ Ioo 0 (2*π) ∧
    phase (-(sectorAngle γ δ)) = terminalCoefficient γ / terminalCoefficient δ := by
  have hn := (hγ.terminal_directions hk hd hQ hm).1
  have hp := (hδ.terminal_directions hk hd hQ hm).1
  refine ⟨gapAngle_bounds hn hp (fun e ↦ hne (hγ.eq_of_terminal hδ hk hd hQ hm e)),?_⟩
  have h₀ : phase 0 = 1 := by simp [phase]
  rw [← zero_sub,phase_sub,h₀,sectorAngle,gapAngle_phase hn hp,one_div,inv_div,
    terminalDirection,terminalDirection,unitDirection,unitDirection,hγ.terminal_norm hk hd hQ hm,
    hδ.terminal_norm hk hd hQ hm,div_div_div_cancel_right₀
      (ofReal_ne_zero.mpr (Real.exp_pos _).ne')]

theorem cross_end_corners (h : EndPatch k Q t P G r ρ) (hr : 0 < r) (hρ : 0 < ρ)
    (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ) (hne : γ ≠ δ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) :
    ∀ᶠ s : ℝ in atTop, ∃ w ∈ ball (0:ℂ) ρ, w ≠ 0 ∧
      crossEnd G w 0 = γ s ∧ crossEnd G w (sectorAngle γ δ) = δ s ∧
      ∀ x, crossEnd G w x ∈ highLevel k Q t (s+metricHeight k Q t) := by
  have hP := fun (w : ℂ) (hw : w ∈ ball (0:ℂ) r) ↦ endMap_deriv hQ (h.2.2.1 w hw).2.1
  have H := (h.2.2.1 _ (mem_ball_self hr)).1
  obtain ⟨hγ₀,_,hg⟩ := hγ.terminal_formula hk hd hQ hm (ball_mem_nhds _ hr) h.1 H hP
  obtain ⟨hδ₀,_,hd'⟩ := hδ.terminal_formula hk hd hQ hm (ball_mem_nhds _ hr) h.1 H hP
  have hw : Tendsto (fun s ↦ endMap P (γ s)⁻¹) atTop (𝓝 0) := by
    have ht := (hP _ (mem_ball_self hr)).continuousAt.tendsto.comp
      (hγ.inverse_limit hk hd hQ hm)
    simpa only [endMap,zero_mul,Function.comp_def] using ht
  have ha := (sectorAngle_info hγ hδ hne hk hd hQ hm).2
  filter_upwards [hg,hd',hγ.eventually_height hk hd hQ hm,
    (hγ.inverse_limit hk hd hQ hm).eventually (ball_mem_nhds _ hr),
    (hδ.inverse_limit hk hd hQ hm).eventually (ball_mem_nhds _ hr),
    hw.eventually (cylinder_level h hρ hk hd hQ)] with s h₁ h₂ h₃ h₄ h₅ h₆
  let w := endMap P (γ s)⁻¹
  have hn : w ≠ 0 := right_ne_zero_of_mul (h₁.trans_ne (inv_ne_zero hγ₀))
  have hf : crossEnd G w 0 = γ s := by
    simp [crossEnd,w,phase,(h.2.2.1 _ h₄).2.2.1]
  have hg' : w * phase (-(sectorAngle γ δ)) = endMap P (δ s)⁻¹ := by
    apply mul_left_cancel₀ (ofReal_ne_zero.mpr (Real.exp_pos s).ne')
    rw [← mul_assoc,ha,h₂,show (Real.exp s:ℂ)*w = _ from h₁]
    field_simp
  refine ⟨w,(h.2.2.1 _ h₄).2.2.2,hn,hf,?_,?_⟩
  · rw [crossEnd,hg',(h.2.2.1 _ h₅).2.2.1,inv_inv]
  · intro x
    exact ⟨(h₆ hn x).1,((h₆ hn x).2.trans (congrArg _ hf)).trans h₃.2⟩

end HeunSpectralTrees.Periods
