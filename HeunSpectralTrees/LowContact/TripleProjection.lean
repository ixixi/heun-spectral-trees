module

public import HeunSpectralTrees.LowContact.TwoContact
public import HeunSpectralTrees.Finite.LowSectorAngles

@[expose] public section

/-! # A separating projection for three tied radial moments -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low
variable {Q : Pole → ℂ} {i : Pole}

theorem fourth_phase : phase 4 2 = Complex.I := by
  rw [phase,angle,show (↑(2:ℤ):ℝ)*(π/((4:ℕ):ℝ)) = π/2 by push_cast;ring,
    Complex.ofReal_div,Complex.ofReal_ofNat,Complex.exp_pi_div_two_mul_I]

def weightedBase (Q : Pole → ℂ) (i : Pole) := phaseWeight i * rayBase Q i

theorem weightedBase_ne (Q : Pole → ℂ) (i : Pole) : weightedBase Q i ≠ 0 :=
  mul_ne_zero (phase_ne _ _) (rayBase_ne _ _)

theorem tiedBase (h : LowRadial.gap Q i = 0) :
    ∃ r : ℝ, 0 < r ∧ weightedBase Q i = (r:ℂ) * Complex.I * weightedBase Q (i+1) := by
  let z := transportExponent Q i
  have hz : z.im = 0 := by
    rw [show z = (Q i-Q (i+1)-Finite.Low.jump i)*((5:ℂ)/4) from rfl,
      show (5:ℂ)/4=↑((5:ℝ)/4) by push_cast;rfl,
      Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.sub_im,Complex.sub_im,jump_im]
    unfold LowRadial.gap at h
    linarith
  have hh := Complex.re_add_im z
  rw [hz,Complex.ofReal_zero,zero_mul,add_zero] at hh
  refine ⟨Real.exp z.re,Real.exp_pos _,?_⟩
  rw [weightedBase,weightedBase,base_change Q i,next_weight (by decide),rephase_next,
    fourth_phase,Complex.ofReal_exp,hh]
  unfold rephase phaseWeight z
  rw [Complex.inv_I]
  linear_combination (phase 4 (-2*(i.val:ℤ))*winding i*rayBase Q (i+1)*
    Complex.exp (transportExponent Q i))*Complex.I_sq

theorem radial_projection (hQ : Good Q) (hg : ∀ j, LowRadial.gap Q j < π)
    (h : LowRadial.gap Q i = 0) (h' : LowRadial.gap Q (i+1) = 0) :
    ∃ T : ℂ, ∀ j, j=i ∨ j=i+1 ∨ j=i+1+1 → 0 < (normalizedW Q j * T).re := by
  obtain ⟨l,u,hw,hr⟩ := triple_interval hQ hg h h'
  refine ⟨turn (-((l/4+u/4)/2)),?_⟩
  intro j hj
  obtain ⟨a,ha,hl,hu⟩ := rotation_interval hQ hw (hr j hj)
  exact ha.phase.real_bound (by linarith) (by linarith) (by linarith)

theorem project_vector {T P : ℂ} (ht : 0 < (normalizedW Q i * T).re)
    {r : ℝ} (hr : 0 < r) (he : weightedBase Q i * P = r*T) :
    0 < (radialVector Q 0 i * P).re := by
  have hh : radialVector Q 0 i * P = (r:ℂ) * (normalizedW Q i * T) := by
    rw [mul_left_comm,← he,normalizedW,weightedBase,radialVector]
    have hn := rayBase_ne Q i
    field_simp
  rw [hh,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_pos hr ht

end Broken
end HeunSpectralTrees.LowContact.Motion
