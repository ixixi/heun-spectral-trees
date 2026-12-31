module
public import HeunSpectralTrees.Phase.Numeric

public section
namespace HeunSpectralTrees.Phase.Grid

set_option maxHeartbeats 18000000 in
theorem halfChunk2 : [42, 45, 48, 51, 54, 57, 60, 63, 66, 69, 72, 75, 78, 81].all (row .half) = true := by decide +kernel

end HeunSpectralTrees.Phase.Grid
