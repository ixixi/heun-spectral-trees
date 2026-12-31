module
public import HeunSpectralTrees.Phase.Numeric

public section
namespace HeunSpectralTrees.Phase.Grid

set_option maxHeartbeats 18000000 in
theorem halfChunk1 : [12, 15, 18, 21, 24, 27, 30, 33, 36, 39].all (row .half) = true := by decide +kernel

end HeunSpectralTrees.Phase.Grid
