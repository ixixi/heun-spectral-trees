module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLUUUUUU : Verified 0 ⟨⟨1153125000,1162500000⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac610c6163084c616308630b9c426d62862b184262b18431858c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLUUUUUL : Verified 0 ⟨⟨1143750000,1153125000⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d6284d62862b18426c686b426b435a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLUUUUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUULLLUUUUUU row0_ULUUUULUUUULLLUUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLUUUULU : Verified 0 ⟨⟨1153125000,1162500000⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d6286d630862b18434c686b436b4358a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLUUUULL : Verified 0 ⟨⟨1143750000,1153125000⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18d6d6b0d686b434c60630363031a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLUUUUL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUULLLUUUULU row0_ULUUUULUUUULLLUUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLUUUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUULLLUUUUU row0_ULUUUULUUUULLLUUUUL

end HeunSpectralTrees.Finite.High.Generated
