module

public import HeunSpectralTrees.Finite.LowLiftScale

@[expose] public section

/-! # The effect of one position on the weighted radical -/

namespace HeunSpectralTrees.Finite.Low.Five

open LowRadial LowContact LowContact.Motion LowContact.Motion.Broken Set Complex
open scoped Real ComplexConjugate

noncomputable section

def rootFactor (z : ℂ) := exp z * exp (z/4)
def initialFactor (q : ListOfLogs) (j : Label) := phaseWeight j * rootFactor (q j)
def multiplier (b : Bool) (i : Label) (q : ListOfLogs) (j : Label) :=
  view b (initialFactor q (index b i j)) / rootFactor (level b i q j)

theorem root_ne (z : ℂ) : rootFactor z ≠ 0 := mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)

theorem root_sub (z w : ℂ) : rootFactor (z-w) = rootFactor z / rootFactor w := by
  rw [rootFactor,sub_div,exp_sub,exp_sub,div_mul_div_comm]; rfl

theorem root_view (b : Bool) (z : ℂ) : view b (rootFactor z) = rootFactor (view b z) := by
  rw [rootFactor,map_mul,← exp_view,← exp_view,map_div₀,map_ofNat]; rfl

theorem phase_i : phase 4 2 = I := by
  rw [phase,angle]
  convert Complex.exp_pi_div_two_mul_I using 2
  push_cast
  ring

theorem multiplier_ne (b : Bool) (i : Label) (q : ListOfLogs) (j : Label) :
    multiplier b i q j ≠ 0 :=
  div_ne_zero ((map_ne_zero (view b)).mpr (mul_ne_zero (phase_ne _ _) (root_ne _))) (root_ne _)

theorem initial_step (q : ListOfLogs) (j : Label) :
    initialFactor q (j+1) = (-I)*initialFactor q j * rootFactor (rise q j) := by
  have he : rootFactor (rise q j) * rootFactor (q j) =
      winding j * rootFactor (q (j+1)) := by
    rw [rise,root_sub,div_mul_cancel₀ _ (root_ne _),rootFactor,rootFactor,exp_add,jump_exp,
      add_div,exp_add,winding,Nat.cast_ofNat]
    ring
  rw [initialFactor,next_weight (by decide),rephase_next,phase_i,inv_I,rephase,initialFactor,
    phaseWeight,← he]
  ring

end
end HeunSpectralTrees.Finite.Low.Five
