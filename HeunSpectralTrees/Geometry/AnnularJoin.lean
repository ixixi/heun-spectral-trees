module

public import HeunSpectralTrees.Geometry.AnnularOverlap
public import HeunSpectralTrees.Geometry.AnnularNormalization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Identifying the integration constant on the inner overlap -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m : ℕ} {H F : ℂ → ℂ} {b L w : ℂ} {V R : AnnularPair → ℂ} {r M K : ℝ}

def movingDefect (k m : ℕ) (H : ℂ → ℂ) (V R : AnnularPair → ℂ) (M : ℝ) (b : ℂ) :=
  initialIntegral k m H M b - (↑(M ^ collisionExponent k m):ℂ) *
    (V (b*M,(M:ℂ)⁻¹) + (Real.log M:ℂ)*R (b*M,(M:ℂ)⁻¹))

def movingResidue (α : ℝ) (R : AnnularPair → ℂ) (M : ℝ) (b : ℂ) :=
  (↑(M^α):ℂ) * R (b*M,(M:ℂ)⁻¹)

theorem annular_overlap_constant (hL : Complex.exp L = b) (hr : 1 < r) (hM : r < M) (hK : M < K)
    (hF : ∀ z ∈ innerPatch K, HasDerivAt F (perturbedForm k m H b z) z)
    (hs : ∀ z ∈ exteriorSlit r ∩ ball (0:ℂ) K,
      SolvesDilation (collisionExponent k m) (annularForm k H) V R (b*z,z⁻¹))
    (hw : w ∈ exteriorSlit r ∩ ball (0:ℂ) K) :
    Complex.exp ((collisionExponent k m:ℂ)*L) * F w -
      annularValue (collisionExponent k m) V R b (L+Complex.log w) =
      Complex.exp ((collisionExponent k m:ℂ)*L) * F M -
        annularValue (collisionExponent k m) V R b (L+Complex.log M) := by
  let U := exteriorSlit r ∩ ball (0:ℂ) K
  let G := fun z => Complex.exp ((collisionExponent k m:ℂ)*L)*F z -
      annularValue (collisionExponent k m) V R b (L+Complex.log z)
  have hd (z) (hz : z ∈ U) : HasDerivAt G 0 z := by
    have hu : z ∈ innerPatch K := ⟨exteriorSlit_subset hr.le hz.1,hz.2⟩
    simpa only [sub_self] using! ((hF _ hu).const_mul
      (Complex.exp ((collisionExponent k m:ℂ)*L))).fun_sub (annular_inner_deriv hL hz.1.2 (hs _ hz))
  have ho : IsOpen U := (exteriorSlit_open r).inter isOpen_ball
  have hM' := zero_lt_one.trans (hr.trans hM)
  have hm : (M:ℂ) ∈ U := by
    refine ⟨⟨?_,Or.inl hM'⟩,(positive_innerPatch (hr.trans hM) hK).2⟩
    rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hM']
  exact ho.is_const_of_deriv_eq_zero
    (annular_overlap_connected (zero_lt_one.trans hr) (hM'.trans hK))
    (show DifferentiableOn ℂ G U from fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).deriv) hw hm

theorem annular_join (hL : Complex.exp L = b) (hr : 1 < r) (hM : r < M) (hK : M < K)
    (ha : ∀ z ∈ ball (0:ℂ) K, AnalyticAt ℂ H (b*z))
    (hF : ∀ z ∈ innerPatch K, HasDerivAt F (perturbedForm k m H b z) z)
    (h₀ : Tendsto F (𝓝[innerSlit] 1) (𝓝 0))
    (hs : ∀ z ∈ exteriorSlit r ∩ ball (0:ℂ) K,
      SolvesDilation (collisionExponent k m) (annularForm k H) V R (b*z,z⁻¹))
    (hw : w ∈ exteriorSlit r ∩ ball (0:ℂ) K) :
    Complex.exp ((collisionExponent k m:ℂ)*L) * F w =
      annularValue (collisionExponent k m) V R b (L+Complex.log w) +
      Complex.exp ((collisionExponent k m:ℂ)*L) *
        (movingDefect k m H V R M b - L * movingResidue (collisionExponent k m) R M b) := by
  have hc := annular_overlap_constant hL hr hM hK hF hs hw
  have hMp := zero_lt_one.trans (hr.trans hM)
  have he : annularValue (collisionExponent k m) V R b (L+Complex.log M) =
      Complex.exp ((collisionExponent k m:ℂ)*L) *
      (↑(M^collisionExponent k m):ℂ) *
        (V (b*M,(M:ℂ)⁻¹) + (L+Real.log M)*R (b*M,(M:ℂ)⁻¹)) := by
    rw [annularValue,annular_point_inner hL (Complex.ofReal_ne_zero.mpr hMp.ne'),
      ← Complex.ofReal_log hMp.le,mul_add (collisionExponent k m:ℂ) L,Complex.exp_add,
      Real.rpow_def_of_pos hMp,Complex.ofReal_exp,Complex.ofReal_mul,
      mul_comm (Real.log M:ℂ) (collisionExponent k m:ℂ)]
  rw [initialIntegral_eq (hr.trans hM) hK ha hF h₀,he] at hc
  rw [sub_eq_iff_eq_add.mp hc,movingDefect,movingResidue]
  ring

end HeunSpectralTrees.Geometry
