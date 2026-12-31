module

public import HeunSpectralTrees.Periods.GeneralPF
public import HeunSpectralTrees.Periods.ClosedAction
import Mathlib.Tactic.Ring

/-! # Relative action differences without minimality or simplicity -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {A B : ℂ → ℂ}

theorem RelativeIntegral.action (h : RelativeIntegral k Q t A)
    (hk : 2 ≤ k) (hQ : Q.Monic) :
    ∃ F, CutAction k Q t F ∧ AnalyticAt ℂ F t ∧
      ∀ᶠ s in 𝓝 t, HasDerivAt F (-A s) s := by
  obtain ⟨w,y,u,G,F,C,M,ρ,r,hf,hc,hu,hr,hw,⟨z,Y,hz,h₀,h₁,h₂,h₃,hm⟩,he⟩ := h
  subst w y
  have hk' : 0 < k := by omega
  have hd₀ := hr.2 _ (show u ∈ ball (0:ℂ) r by rwa [mem_ball,dist_zero_right])
  obtain ⟨ha,_,ht⟩ := hc.germ hf hk
  obtain ⟨ha',_,_⟩ := compact_action k hz.continuous.1 hz.continuous.2 hz.smooth
    (fun x hx => (hz.regular x hx).1)
  obtain ⟨ha'',_⟩ := end_analytic hk' hQ hd₀ hu
  have hder : ∀ᶠ s in 𝓝 t, HasDerivAt (relativeAction k Q t u z Y G F)
      (-(C s + M s + endC k Q u s)) s := by
    filter_upwards [ht,hz.variation hk hm,ball_mem_nhds t zero_lt_one,hc.period]
      with s hs hs' hb hc'
    apply ((hs.add hs').add (end_derivative hk' hQ hd₀ hu hb)).congr_deriv
    rw [hc']
    ring
  exact ⟨_,⟨_,_,_,_,_,_,_,_,_,actionGerm k t z Y t,hf,hc,hu,hr,hw,
    ⟨z,Y,hz,rfl,rfl,h₂,h₃,hm,rfl⟩,rfl,hder⟩,(ha.add ha').add ha'',
    (hder.and he).mono fun _ h ↦ h.2.symm ▸ h.1⟩

theorem RelativeIntegral.pair (h : RelativeIntegral k Q t A) (h' : RelativeIntegral k Q t B)
    (hk : 2 ≤ k) (hQ : Q.Monic) (hd : Q.natDegree = k+1) :
    ∃ F G, CutAction k Q t F ∧ CutAction k Q t G ∧ AnalyticAt ℂ F t ∧ AnalyticAt ℂ G t ∧
      PairedPeriod k Q t (F-G) (fun s ↦ (k:ℂ)*(A s-B s)) ∧
      ∀ᶠ s in 𝓝 t, HasDerivAt F (-A s) s ∧ HasDerivAt G (-B s) s ∧
        HasDerivAt (F-G) (-(A s-B s)) s := by
  obtain ⟨F,hF,hf,hf'⟩ := h.action hk hQ
  obtain ⟨G,hG,hg,hg'⟩ := h'.action hk hQ
  refine ⟨F,G,hF,hG,hf,hg,(hF.paired hG hk hd hQ).of_eq ?_,?_⟩
  · filter_upwards [hf',hg'] with s hs hs'
    rw [hs.deriv,hs'.deriv]
    ring
  · filter_upwards [hf',hg'] with s hs hs'
    exact ⟨hs,hs',(hs.sub hs').congr_deriv (by ring)⟩

end HeunSpectralTrees.Periods
