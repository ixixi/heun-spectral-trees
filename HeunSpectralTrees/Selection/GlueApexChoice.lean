module

public import HeunSpectralTrees.Selection.GlueApexWedge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The large complementary cone wedge has the wrong holonomy at infinity
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial
open scoped Real
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t D a : ℂ} {Γ : Bool → ℝ → ℂ}
    {F G B K : ℂ → ℂ} {c : Bool → ℂ} {R u v y : ℝ}

theorem wedge_band_alternative (hk : 0 < k) {w : ℂ} (h : w.im ∈ Ioo (flatGap k)
    (flatGap k+2*π)) :
    stretch k * w.im ∈ Ioo 0 (2*π) ∧ stretch k * w.im ≠ apexGap k := by
  have h₁ := mul_lt_mul_of_pos_left h.1 (stretch_pos hk)
  have h₂ := mul_lt_mul_of_pos_left h.2 (stretch_pos hk)
  rw [stretch_gap hk] at h₁
  rw [mul_add,stretch_gap hk,stretch_full] at h₂
  exact ⟨⟨(apexGap_mem hk).1.trans h₁,h₂⟩,h₁.ne'⟩

theorem wedge_band_small (hk : 0 < k) {w : ℂ} (h : w.im ∈ Ioo 0 (flatGap k)) :
    stretch k * w.im ∈ Ioo 0 (2*π) ∧ stretch k * w.im ≠ apexGap k := by
  have h₂ := mul_lt_mul_of_pos_left h.2 (stretch_pos hk)
  rw [stretch_gap hk] at h₂
  exact ⟨⟨mul_pos (stretch_pos hk) h.1,h₂.trans (apexGap_mem hk).2⟩,h₂.ne⟩

theorem AdjacentPair.seam_ne (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B K)
    (hc : SeamFormula Γ a B K c) : c true ≠ c false := by
  obtain ⟨P,U,hC⟩ := cylinder_chart h.pos (natDegree_rootPolynomial ξ)
    (monic_rootPolynomial ξ) h.mult t
  rw [(h.outer_gap hd hc hC).1]
  exact fun he ↦ mul_ne_zero (Complex.ofReal_ne_zero.mpr h.width.1.1.ne') Complex.I_ne_zero
    (add_eq_left.mp he)

theorem ApexLines.left_data (h : ApexLines k F G Γ D) (hγ : AdjacentPair ξ t Γ)
    (ha : ApexChart ξ t F G) :
    let g := wedgeInverse k G D
    ∃ R, (∀ w : ℂ, w.re < R → flatImage k (rootPolynomial ξ) t g Complex.exp w) ∧
      MapsTo g (leftBand R 0 (flatGap k)) (rayComplement Γ) ∧
      MapsTo g (leftBand R (flatGap k) (flatGap k+2*π)) (rayComplement Γ) := by
  obtain ⟨R,hR⟩ := eventually_atBot.mp (eventually_comap.mp
    ((ha.flat hγ.pos hγ.mark h.1).and (h.avoid hγ ha)))
  refine ⟨R,fun w hw ↦ (hR _ hw.le w rfl).1,?_,?_⟩
  · intro w hw
    obtain ⟨h₁,h₂⟩ := wedge_band_small (w := w) hγ.pos hw.2
    exact (hR _ hw.1.le w rfl).2 h₁ h₂
  · intro w hw
    obtain ⟨h₁,h₂⟩ := wedge_band_alternative (w := w) hγ.pos hw.2
    exact (hR _ hw.1.le w rfl).2 h₁ h₂

theorem ApexLines.exclude_large (h : ApexLines k F G Γ D) (hγ : AdjacentPair ξ t Γ)
    (ha : ApexChart ξ t F G)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B K)
    (hf : ∀ w : ℂ, w.re < R →
      flatImage k (rootPolynomial ξ) t (wedgeInverse k G D) Complex.exp w)
    (hm : MapsTo (wedgeInverse k G D) (leftBand R (flatGap k) (flatGap k+2*π))
      (rayComplement Γ)) {w : ℂ} (hw : w ∈ leftBand R (flatGap k) (flatGap k+2*π)) :
    wedgeInverse k G D w ∉ pairSector Γ := by
  intro hw'
  have hs := maps_component_of_meeting hm
    (fun z hz ↦ (hf z hz.1).1.continuousAt.continuousWithinAt) (fun _ ↦ hγ.component) hw hw'
  obtain ⟨c,hc⟩ := hγ.seam_constants hd
  have hgap : flatGap k < flatGap k + 2*π := lt_add_of_pos_right _ Real.two_pi_pos
  obtain ⟨d,_,he⟩ := h.constant hγ ha hd hc hs hf hgap
  have hp : phase (2*π) = 1 := by rw [two_mul,phase_add,phase_pi,neg_one_mul,neg_neg]
  have h₁ := he true _ (left_mem_Icc.mpr hgap.le) (by rw [stretch_gap hγ.pos]; rfl)
  have h₂ := he false _ (right_mem_Icc.mpr hgap.le) (by
    rw [mul_add,stretch_gap hγ.pos,stretch_full,hp]
    simp [edgeHeight,phase])
  rw [phase_add,hp,mul_one] at h₂
  exact hγ.seam_ne hd hc (mul_left_cancel₀ (phase_ne _) (h₁.symm.trans h₂))

end HeunSpectralTrees.Selection
