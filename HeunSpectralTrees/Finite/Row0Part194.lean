module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLUUUUUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨93750000,125000000⟩,⟨687500000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c62702e463138816c626311631318886313188b18c098c54432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLUUUUUL : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨93750000,125000000⟩,⟨625000000,687500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ae16c630e170b63584e7171388871388b1898c4432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLUUUUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULLULLUUUUUU row0_ULUUUULLULLUUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLUUUULU : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨109375000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac2e710e7073816e7171388871388b1898c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLUUUULL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨93750000,109375000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1af4d7a2f71a7b8d10e3631a71b18d16313189b1898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLUUUUL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULLULLUUUULU row0_ULUUUULLULLUUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLUUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULLULLUUUUU row0_ULUUUULLULLUUUUL

end HeunSpectralTrees.Finite.High.Generated
