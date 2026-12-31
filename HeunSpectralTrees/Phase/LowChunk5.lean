module
public import HeunSpectralTrees.Phase.FirstRows

public section
namespace HeunSpectralTrees.Phase.Grid

set_option maxHeartbeats 18000000 in
theorem lowChunk5rest : [51, 54, 57, 60, 63].all (row .low) = true := by decide +kernel

theorem lowChunk5 : [48, 51, 54, 57, 60, 63].all (row .low) = true := by
  rw [List.all_eq_true]
  intro i hi
  by_cases h : i = 48
  · rw [h]
    exact low48
  apply List.all_eq_true.mp lowChunk5rest
  simp only [List.mem_cons,List.not_mem_nil] at hi ⊢
  grind

end HeunSpectralTrees.Phase.Grid
