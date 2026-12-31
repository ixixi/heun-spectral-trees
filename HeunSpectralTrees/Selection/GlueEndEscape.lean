module

public import HeunSpectralTrees.Selection.GlueEndCover
public import HeunSpectralTrees.Selection.GlueEndGap
public import HeunSpectralTrees.Selection.GlueRadius
import Mathlib.Tactic.FieldSimp

/-!
# Properness of the developed radius on the outer strip
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Bornology
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a : ℂ} {Γ : Bool → ℝ → ℂ} {B G : ℂ → ℂ}

theorem AdjacentPair.radius_escape (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G) (r : ℝ) :
    ∀ᶠ z in cobounded ℂ, z ∈ pairSector Γ → r < tipRadius k a G z := by
  have hdeg := natDegree_rootPolynomial ξ
  have hQ := monic_rootPolynomial ξ
  obtain ⟨P,U,hC⟩ := cylinder_chart h.pos hdeg hQ h.mult t
  obtain ⟨c,hc⟩ := h.seam_constants hd
  have hgap := (h.outer_gap hd hc hC).2
  obtain ⟨ht,he⟩ := h.end_cover hC
  have hb := ((h.ray false).terminal_limit h.pos hdeg hQ h.mult).1
  let b := terminalCoefficient (Γ false)
  let g := cylinderInverse U b
  let W := fun z ↦ unroll b (exteriorMap P z)
  have hfar : Tendsto (fun z ↦ (W z).re) (cobounded ℂ) atTop := tendsto_comap_iff.mp ht
  filter_upwards [he,ht.eventually hgap,ht.eventually (hC.flat h.pos hdeg hb),
    hfar.eventually (eventually_gt_atTop (r-(c false).re))] with z hz hz' hz'' h₁ hs
  obtain ⟨hi,hi'⟩ := hz hs
  have he' : g (W z) = z := hi'
  rw [← he'] at hs ⊢
  have hf : flatImage k (rootPolynomial ξ) t g id (W z) := hz''.1
  have hn := hf.nonzero h.pos
  have hpow : (deriv g (W z))⁻¹ ^ k = (g (W z)-t) / (rootPolynomial ξ).eval (g (W z)) := by
    obtain ⟨_,_,_,hq,_,hp⟩ := hf
    simp only [deriv_id,one_pow,mul_one] at hp
    rw [inv_pow,eq_div_iff hq,← hp,mul_left_comm,inv_mul_cancel₀ (pow_ne_zero _ hn),mul_one]
  rw [hd.radius_eq h.pos hs hf.2.2.1 hf.2.2.2.1 hpow,← div_eq_mul_inv]
  have he'' : tipField a B G (g (W z)) / deriv g (W z) = W z + c false := hz' hi
  rw [he'']
  exact lt_of_lt_of_le (by rw [Complex.add_re]; exact sub_lt_iff_lt_add.mp h₁)
    (Complex.re_le_norm _)

end HeunSpectralTrees.Selection
