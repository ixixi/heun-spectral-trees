module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULUULULUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨125000000,128906250⟩,⟨968750000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c6a0c6a6b506d6a62b18506b1853185ec2830)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULUULULUL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨125000000,128906250⟩,⟨937500000,968750000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0e04c6063026c6863426b4358c2130)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULUULULU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨125000000,128906250⟩,⟨937500000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULLLUULUULULUU row1_ULUUUULUUUULLLUULUULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULUULULL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨125000000,128906250⟩,⟨937500000,1000000000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c626c70270318130d707318837131883189ad4184)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULUULUL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨125000000,128906250⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULLLUULUULULU row1_ULUUUULUUUULLLUULUULULL

end HeunSpectralTrees.Finite.High.Generated
