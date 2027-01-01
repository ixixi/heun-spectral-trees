module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLLUUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c6863194d630a6c76396b184318ca62b18530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLLUULU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c632c68630363438194e063703196b8831a1b5c418c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLLUULLU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0e06c6063032e263507138837131a83898c4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLLUULLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632d7106b84371388358c2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLLUULL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 0 row0_UUULUULLLUULLU row0_UUULUULLLUULLL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLLUUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row0_UUULUULLLUULU row0_UUULUULLLUULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLLUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row0_UUULUULLLUUU row0_UUULUULLLUUL

end HeunSpectralTrees.Finite.High.Generated
