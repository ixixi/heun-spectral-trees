module

public import HeunSpectralTrees.Finite.Block15

@[expose] public section

/-! The blocks form a chain to limit peak memory even in parallel builds. -/

namespace HeunSpectralTrees.Finite.Low

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4000 in
theorem block_16 :
    audit 4 (((orders 4).drop 64).take 4) = ⟨220,3322,198,0,true⟩ := by
  decide +kernel

end HeunSpectralTrees.Finite.Low
