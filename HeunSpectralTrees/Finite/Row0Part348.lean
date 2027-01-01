module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLULU : Verified 0 ⟨⟨900000000,975000000⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c2e37106bc14e2701635318a8318d8d40a0c61631b18ca630b81c0d8c6502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLULL : Verified 0 ⟨⟨900000000,975000000⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c7863814e061713883dc60a0e36303185a631b1858c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLUL : Verified 0 ⟨⟨900000000,975000000⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULULULLLULU row0_ULULULLLULL

end HeunSpectralTrees.Finite.High.Generated
