module
public import HeunSpectralTrees.Phase.Numeric

public section
namespace HeunSpectralTrees.Phase.Grid

set_option maxHeartbeats 18000000 in
theorem lowChunk4 : [33, 36, 39, 42, 45].all (row .low) = true := by decide +kernel

end HeunSpectralTrees.Phase.Grid
