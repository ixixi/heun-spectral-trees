module

public import HeunSpectralTrees.LowContact.BankContinuity
public import HeunSpectralTrees.LowContact.BankWidth

@[expose] public section

/-! # A principal real lift on the ordered configuration space -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i : Fin (k+1)}

def rotationE (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) := k*((normalizedW Q i).arg/π)

theorem chosen_range (hk : 1 < k) (hQ : Good Q) (i : Fin (k+1)) :
    normalizedW Q i ∈ Complex.slitPlane ∧ Phase (normalizedW Q i) (rotationE Q i/k) ∧
    ∃ l u : ℝ, l ≤ 0 ∧ 0 ≤ u ∧ u-l < k ∧ rotationE Q i ∈ Icc l u ∧
      ∀ t ∈ core, totalAngle Q i t ∈ Icc l u := by
  obtain ⟨l,u,hl,hu,hdu,hd⟩ := ordered_width hQ i
  obtain ⟨a,ha,ha₁,ha₂⟩ := phase_interval hk hQ hdu hd
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have he : a/k < 1 := (div_lt_one hp).mpr (by linarith)
  have he' := ha.arg_eq ((lt_div_iff₀ hp).mpr (by linarith)) he.le
  have eq : rotationE Q i = a := by
    rw [rotationE,he',mul_div_cancel_left₀ _ pi_pos.ne',mul_div_cancel₀ _ hp.ne']
  rw [eq,Complex.mem_slitPlane_iff_arg]
  exact ⟨⟨by rw [he'];exact (mul_lt_of_lt_one_right pi_pos he).ne,ha.1⟩,
    ha,l,u,hl,hu,hdu,⟨ha₁,ha₂⟩,hd⟩

theorem rotationE_cont (hk : 1 < k) (i : Fin (k+1)) :
    ContinuousOn (fun Q => rotationE Q i) {P | Good P} := by
  have h := Complex.continuousOn_arg.comp (normalized_cont hk i)
    (fun _ hQ => (chosen_range hk hQ i).1)
  exact continuousOn_const.mul (h.div_const _)

end Broken
end HeunSpectralTrees.LowContact.Motion
