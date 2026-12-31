module

public import HeunSpectralTrees.Main.RayIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Divided differences of the logarithmic connection -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open Geometry Polynomial Filter Topology MeasureTheory Set

variable {k : ℕ} {Q : ℂ[X]} {t z u : ℂ} {γ : ℝ → ℂ} {ξ : Fin (k+1) → ℂ}

def rationalPart (ξ : Fin (k+1) → ℂ) (t : ℂ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((∑ j, F (ξ j)/(z-ξ j)) - F t/(z-t))/(k:ℂ)

theorem connection_sum (hξ : Q.roots = ↑(List.ofFn ξ)) (t : ℂ)
    (hz : Q.eval z ≠ 0) :
    connection k Q t z = (1/(z-t) - (∑ j, 1/(z-ξ j))) / (k:ℂ) := by
  rw [connection_labels k t hz,hξ,← Fin.univ_val_map,Multiset.map_map]
  rfl

theorem labelled_ne (hξ : Q.roots = ↑(List.ofFn ξ))
    (hz : Q.eval z ≠ 0) (i : Fin (k+1)) : z ≠ ξ i := by
  rintro rfl
  have h : ξ i ∈ (Q.roots.toFinset : Set ℂ) := (rootSet_eq_range hξ).symm ▸ ⟨i,rfl⟩
  exact hz ((mem_roots (by rintro rfl; simp at hz)).mp (Multiset.mem_toFinset.mp h))

theorem divided_connection (hξ : Q.roots = ↑(List.ofFn ξ)) (ht : z ≠ t)
    (hu : u ≠ t) (hz : Q.eval z ≠ 0) (hq : Q.eval u ≠ 0) (hzu : z ≠ u) :
    (connection k Q t u - connection k Q t z)/(z-u) =
      rationalPart ξ t (fun w => 1/(w-u)) z := by
  have form : ∀ w : ℂ, z ≠ w → u ≠ w →
      (1/(z-w)-1/(u-w))/(z-u) = 1/(w-u)/(z-w) := by
    intro w h₁ h₂
    have q₁ := sub_ne_zero.mpr h₁
    have q₂ := sub_ne_zero.mpr h₂
    have q₃ := sub_ne_zero.mpr hzu
    have q₄ := sub_ne_zero.mpr h₂.symm
    field_simp
    ring
  rw [connection_sum hξ t hq,connection_sum hξ t hz,← sub_div,div_right_comm,
    (show ∀ a b c d : ℂ, a-b-(c-d) = (d-b)-(c-a) by intros;ring), ← Finset.sum_sub_distrib]
  unfold rationalPart
  rw [sub_div, Finset.sum_div,form t ht hu]
  simp_rw [fun i => form (ξ i) (labelled_ne hξ hz i) (labelled_ne hξ hq i)]

theorem integrated_rationalPart (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hξ : Q.roots = ↑(List.ofFn ξ)) (z : ℂ) :
    IntegrableOn (fun s => rationalPart ξ t (fun w => 1/(w-γ s)) z) (Ioi (0:ℝ)) ∧
    (∫ s in Ioi (0:ℝ), rationalPart ξ t (fun w => 1/(w-γ s)) z) =
      rationalPart ξ t (rayField γ) z := by
  have h₁ (i : Fin (k+1)) : Integrable (fun s => 1/(ξ i-γ s)/(z-ξ i))
      (volume.restrict (Ioi (0:ℝ))) :=
    (rayField_integrable hγ hk hd hQ hm hq
      (fun s hs => (labelled_ne hξ (hγ.regular hk hd hm hs).2 i).symm)).div_const _
  have h₂ : Integrable (fun s => 1/(t-γ s)/(z-t)) (volume.restrict (Ioi (0:ℝ))) :=
    (rayField_integrable hγ hk hd hQ hm hq
      (fun s hs => (hγ.regular hk hd hm hs).1.symm)).div_const _
  have h₃ := integrable_finsetSum Finset.univ (fun i _ => h₁ i)
  refine ⟨(h₃.sub h₂).div_const _,?_⟩
  unfold rationalPart rayField
  rw [integral_div,integral_sub h₃ h₂, integral_finsetSum _ (fun i _ => h₁ i)]
  simp_rw [integral_div]

end HeunSpectralTrees.Energy
