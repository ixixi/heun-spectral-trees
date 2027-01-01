module

public import HeunSpectralTrees.LowContact.BankAverage
public import HeunSpectralTrees.Finite.LowTransit

@[expose] public section

/-! # Required phase change across a tie of prescribed moments -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low
variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i : Fin (k+1)}

theorem required_phase (hk : 0 < k) (hp : Prescribed none Q) (i : Fin (k+1)) :
    Phase ((winding i * radialMoment Q (i+1) 0) / radialMoment Q i 0) (2/k) := by
  obtain ⟨c,hc,hd⟩ := hp
  obtain ⟨a,ha,he⟩ := hd i
  obtain ⟨b,hb,he'⟩ := hd (i+1)
  change phaseWeight i * radialMoment Q i 0 = c*a at he
  change phaseWeight (i+1) * radialMoment Q (i+1) 0 = c*b at he'
  rw [next_weight hk,rephase_next,rephase] at he'
  apply_fun (phase k 2 * ·) at he'
  rw [mul_inv_cancel_left₀ (phase_ne k 2)] at he'
  have hz : phaseWeight i ≠ 0 := phase_ne _ _
  have hw : radialMoment Q i 0 ≠ 0 := right_ne_zero_of_mul
    (show phaseWeight i * radialMoment Q i 0 ≠ 0 by
      rw [he];exact mul_ne_zero hc (Complex.ofReal_ne_zero.mpr ha.ne'))
  have hn := Complex.ofReal_ne_zero.mpr ha.ne'
  have hh : (winding i * radialMoment Q (i+1) 0) / radialMoment Q i 0 = (↑(b/a):ℂ)*phase k 2 := by
    rw [div_eq_iff hw]
    apply mul_left_cancel₀ hz
    rw [mul_left_comm _ _ (radialMoment Q i 0),he,Complex.ofReal_div]
    rw [phaseWeight,he']
    field_simp
  rw [hh,show phase k 2 = turn (2/k) by
    rw [phase,angle,turn];congr 1;push_cast;ring]
  exact phase_real_mul (div_pos hb ha)

theorem rayBase_ratio (h : LowRadial.gap Q i = 0) :
    normalizedW Q (i+1) / normalizedW Q i =
      (winding i * radialMoment Q (i+1) 0 / radialMoment Q i 0) *
      (cutRate Q i : ℂ) * (cutRate Q i : ℂ)^((k:ℂ)⁻¹) := by
  have he : rayBase Q i = (cutRate Q i:ℂ) * winding i * rayBase Q (i+1) *
      (cutRate Q i:ℂ)^((k:ℂ)⁻¹) := by
    rw [rayBase,rayBase,← rate_tip h,← rate_root h];ring
  rw [normalizedW,normalizedW,he,div_div_eq_mul_div,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
  have hn := rayBase_ne Q (i+1)
  field_simp

theorem normalized_required (hk : 0 < k) (hp : Prescribed none Q) (h : LowRadial.gap Q i = 0) :
    Phase (normalizedW Q (i+1) / normalizedW Q i) (2/k) := by
  rw [rayBase_ratio h,mul_comm _ (cutRate Q i:ℂ)]
  simpa only [add_zero] using phase_mul ((required_phase hk hp i).scale (rate_pos Q i))
    (root_phase k (rate_pos Q i))

end Broken
end HeunSpectralTrees.LowContact.Motion
