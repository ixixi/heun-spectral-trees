module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUUULUU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨93750000,125000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4e2c630a7110e06b1426318d16b143185ad61318dc0e06884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUUULUL : Verified 1 ⟨⟨984374999,1020833333⟩,⟨93750000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d4d630a0c6163438ca631b18c0d38d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUUULU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨93750000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUULULLUUULUU row1_ULUULULLUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUUULL : Verified 1 ⟨⟨947916666,984374999⟩,⟨93750000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ae20e87016d62a62b185071388b1c09c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUUUL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨93750000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULULLUUULU row1_ULUULULLUUULL

end HeunSpectralTrees.Finite.High.Generated
