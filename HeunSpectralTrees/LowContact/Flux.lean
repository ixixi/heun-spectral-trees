module
public import HeunSpectralTrees.LowContact.Cone
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The common holomorphic coefficient and its fourth power -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real Set Filter
open scoped Topology Classical

def pole (P z : ℂ) := (1-z/P)^(-((4:ℂ)⁻¹))
def fourth (z : ℂ) := z^((4:ℂ)⁻¹)

theorem pole_differentiable {P z : ℂ} (h : 1-z/P ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (pole P) z :=
  ((differentiableAt_const (1:ℂ)).sub
    (((hasDerivAt_id' z).differentiableAt).div_const P)).cpow_const h

theorem fourth_differentiable {z : ℂ} (h : z ∈ Complex.slitPlane) :
    DifferentiableAt ℂ fourth z := ((hasDerivAt_id' z).differentiableAt).cpow_const h

theorem pole_norm {P z : ℂ} (hP : P ≠ 0) (hz : z ≠ P) :
    ‖pole P z‖^4 * ‖z-P‖ = ‖P‖ := by
  rw [pole,neg_fourth_power,show 1-z/P=(P-z)/P by field_simp,norm_div,norm_sub_rev P z]
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
  rw [inv_div,div_mul_cancel₀ _ hn]

namespace Sector
variable (s : Sector)

def flux (z : ℂ) := fourth z * pole s.A z * pole s.B z * pole s.X z * pole s.Y z * pole s.Z z

theorem flux_diff {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (h : ∀ P ∈ s.tips, 1-z/P ∈ Complex.slitPlane) : DifferentiableAt ℂ s.flux z := by
  have hv := fun (P : ℂ) (hp : P ∈ s.tips) => pole_differentiable (h P hp)
  exact (((((fourth_differentiable hz).mul (hv s.A (by simp [tips]))).mul
    (hv s.B (by simp [tips]))).mul (hv s.X (by simp [tips]))).mul
    (hv s.Y (by simp [tips]))).mul (hv s.Z (by simp [tips]))

theorem flux_differentiable (hd : 0 < s.d) : DifferentiableOn ℂ s.flux (interior s.cone) := by
  intro z hz
  exact (s.flux_diff (Or.inr ((s.cone_iff hd z).mp hz).1.ne)
    fun _ hP => s.tip_slit hd hz hP).differentiableWithinAt

def distinct : Prop := s.B ≠ s.X ∧ s.B ≠ s.Y ∧ s.X ≠ s.Y

theorem tip_distances (hd : 0 < s.d) (he : s.distinct) (z : ℂ) :
    distances s.tips z = ‖z-s.A‖*(‖z-s.B‖*(‖z-s.X‖*(‖z-s.Y‖*‖z-s.Z‖))) := by
  have hng : ∀ (P : ℂ) (x : ℝ), Phase P (-x) → s.d ≤ x → x ≤ s.y → P.im < 0 := by
    intro P x hp h₁ h₂
    exact hp.im_neg (by linarith [s.hsum,s.hdx]) (by linarith)
  have hB := s.im_B hd
  have hX := hng s.X s.x s.hx s.hdx s.hxy
  have hY := hng s.Y s.y s.hy (s.hdx.trans s.hxy) le_rfl
  have hZ := s.hz.im_pos s.pos_u s.hu
  have hA := s.ha.im_eq
  have ha : s.A ∉ ({s.B,s.X,s.Y,s.Z} : Finset ℂ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (e|e|e|e) <;> rw [e] at hA <;> linarith
  have hb : s.B ∉ ({s.X,s.Y,s.Z} : Finset ℂ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (e|e|e)
    · exact he.1 e
    · exact he.2.1 e
    · rw [e] at hB;linarith
  have hx : s.X ∉ ({s.Y,s.Z} : Finset ℂ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (e|e)
    · exact he.2.2 e
    · rw [e] at hX;linarith
  have hy : s.Y ∉ ({s.Z} : Finset ℂ) := by
    rw [Finset.mem_singleton]
    intro e
    rw [e] at hY
    linarith
  rw [distances,tips,Finset.prod_insert ha,Finset.prod_insert hb,Finset.prod_insert hx,
    Finset.prod_insert hy,Finset.prod_singleton]

def mass := ‖s.A‖*‖s.B‖*‖s.X‖*‖s.Y‖*‖s.Z‖

theorem flux_bound (hd : 0 < s.d) (he : s.distinct) (z : ℂ) (hz : z ∈ interior s.cone) :
    ‖s.flux z‖^4 * distances s.tips z ≤ s.mass*‖z‖ := by
  have hv : ∀ P ∈ s.tips, ‖pole P z‖^4 * ‖z-P‖ = ‖P‖ := by
    intro P hP
    obtain ⟨hn,ho⟩ := s.tip_properties hd P hP
    exact pole_norm hn (fun e => ho (e ▸ hz))
  rw [flux,s.tip_distances hd he,mass]
  simp only [norm_mul,mul_pow,fourth,pos_fourth_power]
  rw [← hv s.A (by simp [tips]),← hv s.B (by simp [tips]),← hv s.X (by simp [tips]),
    ← hv s.Y (by simp [tips]),← hv s.Z (by simp [tips])]
  exact le_of_eq (by ring)

end Sector
end HeunSpectralTrees.LowContact
