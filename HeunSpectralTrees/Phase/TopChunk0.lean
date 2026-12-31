module
public import HeunSpectralTrees.Phase.Numeric

public section
namespace HeunSpectralTrees.Phase.Grid

set_option maxHeartbeats 18000000 in
theorem topChunk0 : [300, 200, 203, 206, 209, 212, 215, 218, 221, 224, 227, 230, 233, 236, 239, 242, 245].all (row .top) = true := by decide +kernel

end HeunSpectralTrees.Phase.Grid
