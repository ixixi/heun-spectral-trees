module
public import HeunSpectralTrees.Phase.Numeric

public section
namespace HeunSpectralTrees.Phase.Grid

set_option maxHeartbeats 8000000 in
theorem low0 : row .low 0 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem low48 : row .low 48 = true := by decide +kernel

end HeunSpectralTrees.Phase.Grid
