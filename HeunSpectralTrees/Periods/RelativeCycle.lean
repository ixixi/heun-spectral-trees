module

public import HeunSpectralTrees.Periods.CyclePF
public import HeunSpectralTrees.Periods.CycleFour
public import HeunSpectralTrees.Periods.BranchSelection
import Mathlib.Tactic.Ring

/-! # Returning to the same mark with a different lifted chain -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {A B : ℂ → ℂ} {γ δ : ℝ → ℂ}

theorem IntegralPeriod.congr (ha : IntegralPeriod k Q t A) (he : A =ᶠ[𝓝 t] B) :
    IntegralPeriod k Q t B := by
  obtain ⟨m,z,y,n,h₁,h₂,h₃⟩ := ha
  exact ⟨m,z,y,n,h₁,h₂,he.symm.trans h₃⟩

theorem IntegralBranch.cut (ha : IntegralBranch k Q t γ A)
    (hγ : IsShortestRay k Q t γ) (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k) :
    ∃ (w y u : ℂ) (G F C M : ℂ → ℂ) (ρ r : ℝ),
      TipPatch k Q t ρ F ∧ TipCut k t w y C ρ F G ∧
      u ≠ 0 ∧ terminalRadius k Q t r ∧ ‖u‖ < r ∧
      ScaledArc k Q t w y u⁻¹ (endY k Q u t 1) M ∧
      ∀ᶠ s in 𝓝 t, -deriv A s = C s + M s + endC k Q u s := by
  obtain ⟨r,R,G,F,_,hr,hR,hn,⟨ρ,hf,hc⟩,⟨d,hd',hw⟩,_,_,h⟩ := ha
  have hz : rayArc γ r R 0 = γ r := by simp [rayArc,rayTime]
  have he : rayLift γ r R 1 = endY k Q (γ R)⁻¹ t 1 := by
    simpa [shiftedLift,shiftFactor] using h.self_of_nhds.2.2.2.2.1.symm
  let M := fun s => (k:ℂ)⁻¹ * etaGerm k t (rayArc γ r R) (rayLift γ r R) s
  refine ⟨_,_,_,_,_,_,M,_,_,hf,hc,inv_ne_zero hn,hd',hw,?_,?_⟩
  · exact ⟨_,_,ordinary_ray hγ hk hd hQ hm hr hR.le,hz,by simp [rayLift,rayTime],
      by simp [rayArc,rayTime],he,Eventually.of_forall (fun _ => rfl)⟩
  filter_upwards [h] with s hs
  rw [hs.2.1.deriv,neg_neg,rayC,relativeC,hz]

/-- A lift with both ends in regularizing charts. The compact arc need
not minimize and carries no condition on its winding. -/
def RelativeIntegral (k : ℕ) (Q : ℂ[X]) (t : ℂ) (A : ℂ → ℂ) : Prop :=
    ∃ (w y u : ℂ) (G F C M : ℂ → ℂ) (ρ r : ℝ),
      TipPatch k Q t ρ F ∧ TipCut k t w y C ρ F G ∧
      u ≠ 0 ∧ terminalRadius k Q t r ∧ ‖u‖ < r ∧
      ScaledArc k Q t w y u⁻¹ (endY k Q u t 1) M ∧
      ∀ᶠ s in 𝓝 t, A s = C s + M s + endC k Q u s

theorem IntegralBranch.relative (ha : IntegralBranch k Q t γ A)
    (hγ : IsShortestRay k Q t γ) (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k) :
    RelativeIntegral k Q t (fun s => -deriv A s) := ha.cut hγ hk hd hQ hm

theorem RelativeIntegral.sub_cycle (ha : RelativeIntegral k Q t A)
    (hb : RelativeIntegral k Q t B) (hk : 2 ≤ k) (hd : Q.natDegree = k+1) :
    IntegralPeriod k Q t (fun s => (k:ℂ)*(A s-B s)) := by
  have hk' : 0 < k := by omega
  obtain ⟨_,_,_,_,_,_,_,_,_,hf,ha',hn,hr,hu,h₁,hA⟩ := ha
  obtain ⟨_,_,_,_,_,_,_,_,_,hj,hb',hn',hr',hv,h₃,hB⟩ := hb
  have h₂ := join_terminal hk hd hn hn' hr hu hr' hv
  have h₄ := join_initial hk hj hb' hf ha'
  apply (closed_four hk' h₁ h₂ h₃ h₄).congr
  filter_upwards [hA,hB] with s hs hs'
  rw [Pi.sub_apply,hs,hs']
  ring

/-- In particular this applies to the return path after continuation
around a loop. Both the integer multiplicities and the contour are fixed
on a single neighbourhood. -/
theorem RelativeIntegral.change (ha : RelativeIntegral k Q t A)
    (hb : RelativeIntegral k Q t B) (hk : 2 ≤ k) (hd : Q.natDegree = k+1) :
    ∃ p, IntegralPeriod k Q t p ∧ AnalyticAt ℂ p t ∧
      ∀ᶠ s in 𝓝 t, A s - B s = (k:ℂ)⁻¹ * p s ∧ pfOperator k Q p s = 0 := by
  have h := ha.sub_cycle hb hk hd
  have hn : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (show k ≠ 0 by omega)
  exact ⟨_,h,h.analytic,(h.pf hk hd.le).mono fun s hs =>
    ⟨(inv_mul_cancel_left₀ hn _).symm,hs⟩⟩

end HeunSpectralTrees.Periods
