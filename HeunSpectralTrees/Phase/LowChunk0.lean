module
public import HeunSpectralTrees.Phase.FirstRows

public section
namespace HeunSpectralTrees.Phase.Grid

set_option maxHeartbeats 18000000 in
theorem lowChunk0rest : [3].all (row .low) = true := by decide +kernel

theorem lowChunk0 : [3, 0].all (row .low) = true := by
  rw [List.all_eq_true]
  intro i hi
  by_cases h : i = 0
  · rw [h]
    exact low0
  apply List.all_eq_true.mp lowChunk0rest
  simp only [List.mem_cons,List.not_mem_nil] at hi ⊢
  grind

end HeunSpectralTrees.Phase.Grid
