module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLULLUUUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨125000000,156250000⟩,⟨687500000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e2c6263110c62711631318886d6a71388738b89c432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLULLUUUL : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨125000000,156250000⟩,⟨625000000,687500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad4d6a0e71713886c60634263031a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLULLUUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULULLULLUUUU row0_ULUUUULULLULLUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLULLUUL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c684c6063426c702638132e717388738b89c4363131a83185cc2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLULLUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULULLULLUUU row0_ULUUUULULLULLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLULLULU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c2c62a63114c62711630b18531c08a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLULLULL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c2c6263114c6271162b1a131c08a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLULLUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULULLULLULU row0_ULUUUULULLULLULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLULLU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨125000000,156250000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULULLULLUU row0_ULUUUULULLULLUL

end HeunSpectralTrees.Finite.High.Generated
