module
public import HeunSpectralTrees.Phase.Numeric

public section
namespace HeunSpectralTrees.Phase.Grid

set_option maxHeartbeats 18000000 in
theorem lowChunk6 : [66, 69, 72, 75, 78, 81, 84].all (row .low) = true := by decide +kernel

end HeunSpectralTrees.Phase.Grid
