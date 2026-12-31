module

public import HeunSpectralTrees.Selection.GlueShore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The absolute developed radius
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t z a : ℂ} {B G g H F : ℂ → ℂ} {U : Set ℂ}

def tipRadius (k : ℕ) (a : ℂ) (G : ℂ → ℂ) (z : ℂ) : ℝ :=
  (‖z-a‖^(k-1)*‖G z‖^k) ^ ((k:ℝ)⁻¹)

theorem SectorDevelopment.radius_continuous (h : SectorDevelopment k Q t a U B G)
    (hk : 0 < k) (hz : z ∈ U) : ContinuousAt (tipRadius k a G) z :=
  ((((continuousAt_id.sub continuousAt_const).norm.pow _).mul
    ((h.analytic_G z hz).continuousAt.norm.pow k)).rpow_const
      (Or.inr (by positivity)))

theorem SectorDevelopment.radius_zero (h : SectorDevelopment k Q t a U B G)
    (hk : 2 ≤ k) : tipRadius k a G a = 0 ∧ ∀ᶠ z in 𝓝[≠] a, 0 < tipRadius k a G z := by
  have hk' : 0 < k := by omega
  refine ⟨?_,?_⟩
  · simp [tipRadius,zero_pow (show k-1 ≠ 0 by omega),Real.zero_rpow (by positivity :
      ((k:ℝ)⁻¹) ≠ 0)]
  · filter_upwards [self_mem_nhdsWithin,((h.analytic_G a h.tip).continuousAt.eventually_ne
      (h.tip_nonzero hk')).filter_mono nhdsWithin_le_nhds] with z hz hz'
    exact Real.rpow_pos_of_pos (mul_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) _)
      (pow_pos (norm_pos_iff.mpr hz') _)) _

theorem SectorDevelopment.radius_eq (h : SectorDevelopment k Q t a U B G)
    (hk : 0 < k) (hz : z ∈ U) (hne : z ≠ t) (hq : Q.eval z ≠ 0)
    {d : ℂ} (hd : d^k = (z-t)/Q.eval z) :
    tipRadius k a G z = ‖tipField a B G z * d‖ := by
  have hn := h.nonzero _ hz
  have hd' : d ≠ 0 := fun he ↦ div_ne_zero (sub_ne_zero.mpr hne) hq
    (by rw [← hd,he,zero_pow hk.ne'])
  have hB : B z ^ k = d^k * (z-a) := by
    apply mul_right_cancel₀ hq
    rw [h.power _ hz,hd,mul_right_comm,div_mul_cancel₀ _ hq]
  have h₁ : z-a ≠ 0 := right_ne_zero_of_mul (hB.symm.trans_ne (pow_ne_zero _ hn))
  have he : (tipField a B G z * d)^k = (z-a)^(k-1)*G z^k := by
    rw [tipField,mul_pow,div_pow,mul_pow,hB]
    rw [show (z-a)^k = (z-a)^(k-1)*(z-a) by
      rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ k by omega)]]
    field_simp
  have hh := congrArg norm he
  rw [norm_mul,norm_pow,norm_pow,norm_pow] at hh
  rw [tipRadius,← hh,Real.pow_rpow_inv_natCast (norm_nonneg _) hk.ne']

end HeunSpectralTrees.Selection
