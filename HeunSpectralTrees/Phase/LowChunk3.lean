module
public import HeunSpectralTrees.Phase.Numeric

public section
namespace HeunSpectralTrees.Phase.Grid

set_option maxHeartbeats 18000000 in
theorem lowChunk3 : [18, 21, 24, 27, 30].all (row .low) = true := by decide +kernel

end HeunSpectralTrees.Phase.Grid
