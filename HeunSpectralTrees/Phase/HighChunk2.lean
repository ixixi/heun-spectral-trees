module
public import HeunSpectralTrees.Phase.Numeric

public section
namespace HeunSpectralTrees.Phase.Grid

set_option maxHeartbeats 18000000 in
theorem highChunk2 : [168, 171, 174, 177, 180, 183, 186, 189, 192, 195, 198].all (row .high) = true := by decide +kernel

end HeunSpectralTrees.Phase.Grid
