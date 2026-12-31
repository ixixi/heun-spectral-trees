module

public import HeunSpectralTrees.Selection.SectorWinding
import Mathlib.Tactic.Linarith

/-!
# Choosing compatible angular lifts for any ordered pair of rays
-/

@[expose] public section

open Polynomial Filter Topology Set
open scoped Real
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ δ : ℝ → ℂ}

theorem sector_pair (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ)
    (hne : γ ≠ δ) (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (ht : Q.eval t ≠ 0) :
    ∃ a b c d, RadialAngles γ t a b ∧ RadialAngles δ t c d ∧ a-c ∈ Ioo 0 (2*π) := by
  obtain ⟨x,hx,hx',hX⟩ := hγ.departure_coefficient hk hd hQ hm ht
  obtain ⟨y,hy,hy',hY⟩ := hδ.departure_coefficient hk hd hQ hm ht
  have h : unitDirection y ≠ unitDirection x := by
    intro he
    have heq := unitDirection_inj hx (hx'.trans hy'.symm) he.symm
    rw [← heq] at hY
    exact hne (hγ.eq_of_coefficient hδ hk hd hQ hm ht hx hX hY)
  obtain ⟨_,hα,hβ⟩ := cutAngle_spec (direction_norm_one hx) (direction_norm_one hy) h
  let a := cutAngle (unitDirection x) (unitDirection y) + (π + y.arg)
  have ha : phase a = unitDirection x := by
    unfold a
    rw [phase_add,phase_add,phase_pi,phase_arg hy,neg_one_mul,hβ,
      div_mul_cancel₀ _ (neg_ne_zero.mpr (norm_ne_zero_iff.mp
        (show ‖unitDirection y‖ ≠ 0 by rw [direction_norm_one hy]; exact one_ne_zero)))]
  obtain ⟨b,hb⟩ := hγ.radial_angles hk hd hQ hm (a := a)
    (by rw [ha]; exact (hγ.direction_limits hk hd hQ hm ht hx hX).1)
  obtain ⟨d,hd'⟩ := hδ.radial_angles hk hd hQ hm (a := y.arg)
    (by rw [phase_arg hy]; exact (hδ.direction_limits hk hd hQ hm ht hy hY).1)
  refine ⟨a,b,y.arg,d,hb,hd',?_⟩
  unfold a
  constructor <;> linarith [hα.1,hα.2]

end HeunSpectralTrees.Selection
