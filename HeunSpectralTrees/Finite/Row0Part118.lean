module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLULUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x1f9c98e4e724ca142)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLULULUUU : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x188c44c6063422d46b026b435a116f71a6235813581ae0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLULULUUL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e26c6234e0630263031a132e7a713181b11ac0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLULULUU : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUULLULULUUU row0_ULUUUULUUULLULULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLULULUL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1cc622c6263116f196318ca0e631163131c08b63131898c44c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLULULU : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUUULLULULUU row0_ULUUUULUUULLULULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLULULL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x1fcde68a1428)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLULUL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULUUULLULULU row0_ULUUUULUUULLULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUULLULUU row0_ULUUUULUUULLULUL

end HeunSpectralTrees.Finite.High.Generated
