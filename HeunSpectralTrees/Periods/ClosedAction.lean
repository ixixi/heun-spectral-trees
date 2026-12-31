module

public import HeunSpectralTrees.Periods.CutAction
public import HeunSpectralTrees.Periods.InitialOmega
public import HeunSpectralTrees.Periods.TailOmega
public import HeunSpectralTrees.Periods.PairedPeriod
import Mathlib.Tactic.Ring

/-! # The action and its derivative on a common fixed integer cycle -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {A B : ℂ → ℂ} {γ δ : ℝ → ℂ}

theorem CutAction.paired (ha : CutAction k Q t A) (hb : CutAction k Q t B)
    (hk : 2 ≤ k) (hd : Q.natDegree = k+1) (hQ : Q.Monic) :
    PairedPeriod k Q t (A-B) (fun s => (k:ℂ)*(deriv B s - deriv A s)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hf,ha',hn,hr,hu,h₁,hA₀,hA⟩ := ha
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hj,hb',hn',hr',hv,h₃,hB₀,hB⟩ := hb
  have h₂ := join_terminal_marked hk hd hQ hn hn' hr hu hr' hv
  have h₄ := join_initial_marked hk hj hb' hf ha'
  refine (paired_four (L := A-B) hk h₁ h₂ h₃ h₄ ?_ ?_).of_eq ?_
  · rw [Pi.sub_apply,hA₀,hB₀]
    ring
  · filter_upwards [hA,hB] with s hs hs'
    exact (hs.sub hs').congr_deriv (by rw [Pi.sub_apply]; ring)
  filter_upwards [hA,hB] with s hs hs'
  rw [hs.deriv,hs'.deriv,Pi.sub_apply]
  ring

theorem IntegralBranch.paired (ha : IntegralBranch k Q t γ A)
    (hb : IntegralBranch k Q t δ B) (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ)
    (hk : 2 ≤ k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) :
    ∃ n : ℤ, PairedPeriod k Q t (liftedAction (A-B) n)
      (fun s => (k:ℂ)*(deriv B s - deriv A s)) := by
  have hk' : 0 < k := by omega
  obtain ⟨m,h₁⟩ := ha.cut_action hγ hk' hd hQ hm
  obtain ⟨n,h₂⟩ := hb.cut_action hδ hk' hd hQ hm
  have he : liftedAction (A-B) (m-n) = liftedAction A m - liftedAction B n := by
    funext s
    simp only [liftedAction,Pi.sub_apply,Int.cast_sub]
    ring
  refine ⟨m-n,?_⟩
  rw [he]
  apply (h₁.paired h₂ hk hd hQ).of_eq
  filter_upwards with s
  unfold liftedAction
  rw [deriv_add_const,deriv_add_const]

end HeunSpectralTrees.Periods
