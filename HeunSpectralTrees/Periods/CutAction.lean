module

public import HeunSpectralTrees.Periods.OmegaArc

/-! # Cutting a selected action into its three arc contributions -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {A B : ℂ → ℂ} {γ δ : ℝ → ℂ}

def CutAction (k : ℕ) (Q : ℂ[X]) (t : ℂ) (A : ℂ → ℂ) : Prop :=
    ∃ (w y u : ℂ) (G F C M : ℂ → ℂ) (ρ r : ℝ) (m : ℂ),
      TipPatch k Q t ρ F ∧ TipCut k t w y C ρ F G ∧
      u ≠ 0 ∧ terminalRadius k Q t r ∧ ‖u‖ < r ∧
      MarkedArc k Q t w y u⁻¹ (endY k Q u t 1) M m ∧
      A t = tipAction k w G F t + m + endAction k Q u t ∧
      ∀ᶠ s in 𝓝 t, HasDerivAt A (-(C s + M s + endC k Q u s)) s

def liftedAction (A : ℂ → ℂ) (n : ℤ) (s : ℂ) := A s + n * (2 * Real.pi * I)

theorem IntegralBranch.cut_action (ha : IntegralBranch k Q t γ A)
    (hγ : IsShortestRay k Q t γ) (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k) :
    ∃ n : ℤ, CutAction k Q t (liftedAction A n) := by
  obtain ⟨r,R,G,F,n,hr,hR,hn,⟨ρ,hf,hc⟩,⟨d,hd',hw⟩,_,_,h⟩ := ha
  have hz : rayArc γ r R 0 = γ r := by simp [rayArc,rayTime]
  have he : rayLift γ r R 1 = endY k Q (γ R)⁻¹ t 1 := by
    simpa [shiftedLift,shiftFactor] using h.self_of_nhds.2.2.2.2.1.symm
  let M := fun s => (k:ℂ)⁻¹ * etaGerm k t (rayArc γ r R) (rayLift γ r R) s
  let m := actionGerm k t (rayArc γ r R) (rayLift γ r R) t
  refine ⟨n,_,_,_,_,_,_,M,_,_,m,hf,hc,inv_ne_zero hn,hd',hw,?_,?_,?_⟩
  · exact ⟨_,_,ordinary_ray hγ hk hd hQ hm hr hR.le,hz,by simp [rayLift,rayTime],
      by simp [rayArc,rayTime],he,Eventually.of_forall (fun _ => rfl),rfl⟩
  · rw [liftedAction,← h.self_of_nhds.1,rayAction,relativeAction,hz]
  filter_upwards [h] with s hs
  have hv := hs.2.1.add_const (n * (2 * Real.pi * I))
  rw [rayC,relativeC,hz] at hv
  exact hv

end HeunSpectralTrees.Periods
