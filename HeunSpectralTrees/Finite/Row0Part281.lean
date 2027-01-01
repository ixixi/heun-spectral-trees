module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUULLUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2e27116c627116313188b0c6063016b431a0b6b431a0b9c41ae20584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUULLUULU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0d7106c6063132d68631318836b43898c4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUULLUULL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c686e063132c606b14363035a194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUULLUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLLUULLUULU row0_ULUUULLLUULLUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUULLUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLLUULLUUU row0_ULUUULLLUULLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUULLUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6e32c7363190c7136319713189b98c4c84d6b62b158630b185b185c4c2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUULLU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLLUULLUU row0_ULUUULLLUULLUL

end HeunSpectralTrees.Finite.High.Generated
