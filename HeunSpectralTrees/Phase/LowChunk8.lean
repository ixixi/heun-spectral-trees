module
public import HeunSpectralTrees.Phase.Numeric

public section
namespace HeunSpectralTrees.Phase.Grid

set_option maxHeartbeats 18000000 in
theorem lowChunk8 : [111, 114, 117, 120, 123, 126, 129, 132, 135, 138, 141, 144].all (row .low) = true := by decide +kernel

end HeunSpectralTrees.Phase.Grid
