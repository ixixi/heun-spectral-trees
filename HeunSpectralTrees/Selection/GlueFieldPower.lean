module

public import HeunSpectralTrees.Selection.GlueRootRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The exact complex power of a local development
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t z a : ℂ} {B G g H F : ℂ → ℂ} {U : Set ℂ}

theorem SectorDevelopment.field_power (h : SectorDevelopment k Q t a U B G)
    (hk : 0 < k) (hz : z ∈ U) (hne : z ≠ t) (hq : Q.eval z ≠ 0)
    {d : ℂ} (hd : d^k = (z-t)/Q.eval z) :
    (tipField a B G z * d)^k = (z-a)^(k-1)*G z^k := by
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
  exact he

theorem SectorDevelopment.power_pull (h : SectorDevelopment k Q t a U B G)
    (hk : 0 < k) (hz : g z ∈ U) (hg : flatImage k Q t g H z) :
    (tipField a B G (g z) * deriv H z / deriv g z)^k = (g z-a)^(k-1)*G (g z)^k := by
  rw [mul_div_assoc,h.field_power hk hz hg.2.2.1 hg.2.2.2.1 (hg.pull hk)]

end HeunSpectralTrees.Selection
