module

public import HeunSpectralTrees.LowContact.FourthEntry

@[expose] public section

/-! # Phase change for different adjacent directions -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low
variable {Q : Pole → ℂ} {i : Pole} {a b : ℝ}

def transportExponent (Q : Pole → ℂ) (i : Pole) :=
  (Q i - Q (i+1) - Finite.Low.jump i) * ((5:ℂ)/4)

theorem base_change (Q : Pole → ℂ) (i : Pole) :
    rayBase Q i = winding i * rayBase Q (i+1) * Complex.exp (transportExponent Q i) := by
  simp only [rayBase,tips,winding,transportExponent,Nat.cast_ofNat]
  have hg := jump_exp i
  conv_rhs => rw [← mul_one (Complex.exp ((Q i - Q (i+1) - Finite.Low.jump i) * (5/4))),← hg]
  simp only [← Complex.exp_add]
  congr 1
  ring

theorem normal_change (Q : Pole → ℂ) (i : Pole) :
    normalizedW Q (i+1) / normalizedW Q i =
    (winding i * radialMoment Q (i+1) 0 / radialMoment Q i 0) *
      Complex.exp (transportExponent Q i) := by
  rw [normalizedW,normalizedW,base_change Q i,div_div_eq_mul_div,div_eq_mul_inv,div_eq_mul_inv,
    div_eq_mul_inv]
  have hn := rayBase_ne Q (i+1)
  field_simp

theorem phase_normal (hp : Prescribed none Q) (i : Pole) :
    Phase (normalizedW Q (i+1) / normalizedW Q i) ((2 - 5 * opening Q i)/4) := by
  rw [normal_change]
  have he := phase_mul (required_phase (by decide) hp i) (exp_direction (transportExponent Q i))
  have hh : (transportExponent Q i).im = -LowRadial.gap Q i * (5/4) := by
    rw [transportExponent,show (5:ℂ)/4=↑((5:ℝ)/4) by push_cast;rfl,
      Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.sub_im,Complex.sub_im,jump_im,
      LowRadial.gap]
    ring
  rw [hh,Nat.cast_ofNat,show (2:ℝ)/4 + -LowRadial.gap Q i * (5/4)/π =
    (2-5*opening Q i)/4 by rw [opening];ring] at he
  exact he

theorem lift_step (hp : Prescribed none Q) (ha : Rotation Q i a)
    (hb : Rotation Q (second i) b) (hl : -4 < b-a) (hu : b-a < 4)
    (hj : opening Q i ∈ Icc 0 1) :
    b-a = 2-5*opening Q i := by
  have hd := hb.phase.div ha.phase
  rw [← sub_div] at hd
  exact phase_unique hd (phase_normal hp i) (by norm_num) hl hu
    (by linarith [hj.2]) (by linarith [hj.1])

end Broken
end HeunSpectralTrees.LowContact.Motion
