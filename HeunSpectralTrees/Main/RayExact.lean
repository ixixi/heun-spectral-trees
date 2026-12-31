module

public import HeunSpectralTrees.Main.RayLink
public import HeunSpectralTrees.Main.RayTipGauge
public import HeunSpectralTrees.Main.RayEndGauge
import Mathlib.Tactic.Ring

/-! # Exact transport laws at the cone and at the cylindrical end -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Geometry Polynomial Set Filter Topology Complex
open scoped Real

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ}
variable {ι : Type*} [Fintype ι] {Γ : ι → ℝ → ℂ} {i j : ι}
variable {a b : ι → ℝ} {c : ι → ℂ}

theorem endpoint_transport (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 1 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hinj : Function.Injective Γ)
    (hc : ∑ i, c i = 0) (ht : weightedField Γ c t = 0)
    (hA : ∀ m, RadialAngles (Γ m) t (a m) (b m)) (ha : Adjacent a i j) :
    let F := weightedField Γ c
    initialTrace F (Γ j) - (-2*I)*(π:ℂ)*c j =
      phase (coneExponent k * (a j-a i)) * initialTrace F (Γ i) ∧
    terminalTrace F (Γ j) - (-2*I)*(π:ℂ)*c j = terminalTrace F (Γ i) := by
  intro F
  have hk' : 0 < k := by omega
  obtain ⟨ξ,hξ⟩ := exists_root_labels hd
  have he := trace_ends hγ hk hd hQ hm hq hξ hc ht
  constructor
  · obtain ⟨V,B,hV⟩ := tip_frame hk hq (rational_continuous_tip hξ hq ht)
    choose θ hθ using fun m => passage_tip (hγ m) hk' hd hQ hm hq (hA m)
    have h := trace_link hγ hk' hd hQ hm hq hξ hinj hV hθ ha
      (P := fun m => initialTrace F (Γ m)) (fun m => (he m).2.1.comp
        (crossing_limit_tip (hγ m) hk' hd hQ hm))
    rw [sub_neg_eq_add] at h
    rw [coneExponent,one_div]
    exact h
  · have hn := neutral_cancellation hγ hk' hd hQ hm hq hξ hc ht
    obtain ⟨V,B,hV⟩ := end_frame hk' hξ hQ ht hn.1 hn.2
    choose θ hθ using fun m => passage_end (hγ m) hk' hd hQ hm (hA m)
    have h := trace_link hγ hk' hd hQ hm hq hξ hinj hV hθ
      (ha.transfer hγ hk' hd hQ hm hA) (P := fun m => terminalTrace F (Γ m))
      (fun m => (he m).1.comp (crossing_limit_end (hγ m) hk' hd hQ hm))
    simp only [sub_self,zero_mul,phase,ofReal_zero,Complex.exp_zero,one_mul] at h
    exact h

end HeunSpectralTrees.Energy
