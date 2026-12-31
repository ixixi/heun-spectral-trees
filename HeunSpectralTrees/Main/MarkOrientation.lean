module

public import HeunSpectralTrees.Main.MarkPolygon
import Mathlib.Tactic.Linarith

/-! # Transfer of the strict sign in departure and terminal order -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Transfer
open Selection Geometry Energy Set Filter Topology Complex Polynomial
open scoped Real ComplexConjugate
variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ δ ε : ℝ → ℂ} {a b d : ℝ}

set_option maxHeartbeats 800000 in
theorem orientation_departure (hk : 3 ≤ k) (hf : FullOrientation k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k)
    (ht : Q.eval t ≠ 0)
    (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ) (hε : IsShortestRay k Q t ε)
    (ha : Starts γ t a) (hb : Starts δ t b) (hc : Starts ε t d)
    (hab : a < b) (hbd : b < d) (hda : d < a+2*π) :
    signedArea (rayMoment γ t) (rayMoment δ t) (rayMoment ε t) < 0 := by
  have hlong := exists_long_gap hγ hδ hε hk hd hQ hm ht ha hb hc hab hbd hda
  obtain ⟨ξ,hξ⟩ := exists_root_labels hd
  have he := rootPolynomial_of_monic hQ hξ
  subst Q
  have hr : RegularMark (ξ,t) := ⟨hm,ht⟩
  have hk' : 2 ≤ k := by omega
  rcases hlong with h|h|h
  · exact long_area (p := (ξ,t)) hk' hf hr hγ hδ hε ⟨a,b,d,ha,hb,hc,hab,hbd,hda,h⟩
  · rw [signedArea_cyclic]
    exact long_area (p := (ξ,t)) hk' hf hr hδ hε hγ ⟨b,d,a+2*π,hb,hc,ha.turn,hbd,hda,by linarith,h⟩
  · rw [signedArea_cyclic,signedArea_cyclic (rayMoment δ t)]
    exact long_area (p := (ξ,t)) hk' hf hr hε hγ hδ
      ⟨d,a+2*π,b+2*π,hc,ha.turn,hb.turn,hda,by linarith,by linarith,h⟩

theorem terminal_order (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ht : Q.eval t ≠ 0)
    (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ) (hε : IsShortestRay k Q t ε)
    (ha : terminalDirection γ = phase a) (hb : terminalDirection δ = phase b)
    (hc : terminalDirection ε = phase d)
    (hab : a < b) (hbd : b < d) (hda : d < a+2*π) :
    ∃ x y z, Starts γ t x ∧ Starts δ t y ∧ Starts ε t z ∧
      x < y ∧ y < z ∧ z < x+2*π := by
  have hg : γ ≠ δ := fun he => phase_gap_ne (show b-a ∈ Ioo 0 (2*π) from
    ⟨by linarith,by linarith⟩) (hb.symm.trans ((congrArg terminalDirection he.symm).trans ha))
  have he : γ ≠ ε := fun h => phase_gap_ne (show d-a ∈ Ioo 0 (2*π) from
    ⟨by linarith,by linarith⟩) (hc.symm.trans ((congrArg terminalDirection h.symm).trans ha))
  obtain ⟨x,_,hx⟩ := starts_arg hγ hk hd hQ hm ht
  obtain ⟨y,hy,hy'⟩ := starts_after hγ hδ hk hd hQ hm ht hg hx
  obtain ⟨z,hz,hz'⟩ := starts_after hγ hε hk hd hQ hm ht he hx
  obtain ⟨u,hu⟩ := hγ.radial_angles hk hd hQ hm hx
  obtain ⟨v,hv⟩ := hδ.radial_angles hk hd hQ hm hy'
  obtain ⟨w,hw⟩ := hε.radial_angles hk hd hQ hm hz'
  have h₁ := phase_inj_of_Ioo (hv.order hu hδ hγ hk hd hQ hm hy)
    (show b-a ∈ Ioo 0 (2*π) from ⟨by linarith,by linarith⟩)
    (by rw [phase_sub,phase_sub,hv.terminal hδ hk hd hQ hm,hu.terminal hγ hk hd hQ hm,ha,hb])
  have h₂ := phase_inj_of_Ioo (hw.order hu hε hγ hk hd hQ hm hz)
    (show d-a ∈ Ioo 0 (2*π) from ⟨by linarith,by linarith⟩)
    (by rw [phase_sub,phase_sub,hw.terminal hε hk hd hQ hm,hu.terminal hγ hk hd hQ hm,ha,hc])
  refine ⟨x,y,z,hx,hy',hz',sub_pos.mp hy.1,?_,by linarith [hz.2]⟩
  by_contra! h
  rcases h.eq_or_lt with h|h
  · rw [h] at hz'
    have h' := hδ.eq_of_direction hε hk hd hQ hm ht hy' hz'
    rw [h'] at hb
    exact phase_gap_ne (show d-b ∈ Ioo 0 (2*π) from ⟨by linarith,by linarith⟩)
      (hc.symm.trans hb)
  · have hh := hv.order hw hδ hε hk hd hQ hm
      ⟨sub_pos.mpr h,by linarith [hy.2,hz.1]⟩
    linarith [hh.1]

theorem orientation_terminal (hk : 3 ≤ k) (hf : FullOrientation k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k)
    (ht : Q.eval t ≠ 0)
    (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ) (hε : IsShortestRay k Q t ε)
    (ha : terminalDirection γ = phase a) (hb : terminalDirection δ = phase b)
    (hc : terminalDirection ε = phase d)
    (hab : a < b) (hbd : b < d) (hda : d < a+2*π) :
    (conj (rayMoment δ t - rayMoment γ t) * (rayMoment ε t - rayMoment γ t)).im < 0 := by
  obtain ⟨_,_,_,hx,hy,hz,hxy,hyz,hzx⟩ :=
    terminal_order (by omega) hd hQ hm ht hγ hδ hε ha hb hc hab hbd hda
  exact orientation_departure hk hf hd hQ hm ht hγ hδ hε hx hy hz hxy hyz hzx

end HeunSpectralTrees.Transfer
