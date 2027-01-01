module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUULLUUU : Verified 1 ⟨⟨1039062499,1057291666⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c710c61738884e71631318886313188b1898c4426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUULLUUL : Verified 1 ⟨⟨1039062499,1057291666⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610c6163884e71631318886313188b18d8c4426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUULLUU : Verified 1 ⟨⟨1039062499,1057291666⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULLULUULLUUU row1_ULUUUULLULUULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUULLULU : Verified 1 ⟨⟨1020833333,1039062499⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610c6163086c616308738b89c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUULLULL : Verified 1 ⟨⟨1020833333,1039062499⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2c610c6163086c616308630b9c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUULLUL : Verified 1 ⟨⟨1020833333,1039062499⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULLULUULLULU row1_ULUUUULLULUULLULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUULLU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLULUULLUU row1_ULUUUULLULUULLUL

end HeunSpectralTrees.Finite.High.Generated
