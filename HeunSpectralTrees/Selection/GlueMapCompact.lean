module

public import HeunSpectralTrees.Selection.GlueChart
public import HeunSpectralTrees.Selection.GlueFibre

/-!
# Properness and the singleton fibre over the developed origin
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a : ℂ}
    {Γ : Bool → ℝ → ℂ} {B G P : ℂ → ℂ}

theorem Developed.proper (hp : Developed k t a Γ G P) (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G) :
    ProperChart (pairSector Γ) P := by
  refine ⟨h.open_sector,fun x hx ↦ ⟨hp.unfolding.analytic _ hx,
    hp.unfolding.regular_everywhere h hd hx⟩,hp.continuous,?_⟩
  intro r
  let L := ‖wedgeTip k (seamWidth Γ)‖
  apply (h.radius_proper hd ((r^(k-1)*L^k)^((k:ℝ)⁻¹))).of_isClosed_subset
    (hp.continuous.norm.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic)
  rintro z ⟨hz,hz'⟩
  refine ⟨hz,?_⟩
  rw [hp.radius h hd hz]
  exact Real.rpow_le_rpow (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz' _)
      (pow_nonneg (norm_nonneg _) _)) (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem Developed.single_tip (hp : Developed k t a Γ G P) (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G) :
    SingleFibre (pairSector Γ) P 0 := by
  refine ⟨a,⟨hd.tip,hp.unfolding.tip⟩,?_⟩
  rintro z ⟨hz,he⟩
  by_contra hn
  exact hp.unfolding.not_zero hz hn (h.development_nonzero hd z hz) h.order he

end HeunSpectralTrees.Selection
