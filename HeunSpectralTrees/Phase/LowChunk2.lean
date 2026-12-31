module
public import HeunSpectralTrees.Phase.Numeric

public section
namespace HeunSpectralTrees.Phase.Grid

set_option maxHeartbeats 18000000 in
theorem lowChunk2 : [6, 9, 12, 15].all (row .low) = true := by decide +kernel

end HeunSpectralTrees.Phase.Grid
