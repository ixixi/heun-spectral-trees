module
public import HeunSpectralTrees.Phase.Numeric

public section
namespace HeunSpectralTrees.Phase.Grid

set_option maxHeartbeats 18000000 in
theorem halfChunk0 : [3, 0, 1, 2, 150, 6, 9].all (row .half) = true := by decide +kernel

end HeunSpectralTrees.Phase.Grid
