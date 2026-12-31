module
public import HeunSpectralTrees.Phase.Numeric

public section
namespace HeunSpectralTrees.Phase.Grid

set_option maxHeartbeats 18000000 in
theorem lowChunk7 : [87, 90, 93, 96, 99, 102, 105, 108].all (row .low) = true := by decide +kernel

end HeunSpectralTrees.Phase.Grid
