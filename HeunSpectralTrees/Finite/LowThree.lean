module

public import HeunSpectralTrees.Finite.Low

@[expose] public section

namespace HeunSpectralTrees.Finite.Low

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4000 in
theorem table_three : audit 3 (orders 3) = ⟨64,512,64,0,true⟩ := by decide +kernel

end HeunSpectralTrees.Finite.Low
