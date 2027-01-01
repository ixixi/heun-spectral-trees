module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLUUUUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c622c7a63110c7a63117b8d3de884c62711631318886313188b1e98c4422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLUUUUL : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263110c626311631318884e27963131888631318cb1898c6422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLUUUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUULLLUUUUU row0_ULUUUULUULLLUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLUUULU : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e2c6263110c626311631318884e7171388713cb1898c4422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLUUULL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2e27110c62711631318884e71738871b8b189c6422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLUUUL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUULLLUUULU row0_ULUUUULUULLLUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUULLLUUUU row0_ULUUUULUULLLUUUL

end HeunSpectralTrees.Finite.High.Generated
