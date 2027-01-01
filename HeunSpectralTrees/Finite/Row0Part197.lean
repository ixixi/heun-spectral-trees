module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLULUUUU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨109375000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18ac616c6263190c736399739b9cc84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLULUUUL : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨93750000,109375000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c7a0c6263d02f7a7bd17b8d3dc6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLULUUU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULLULLULUUUU row0_ULUUUULLULLULUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLULUUL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4f2c627110c62631963d31cc84d687030b630b185b18d8c6422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLULUU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULLULLULUUU row0_ULUUUULLULLULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLULUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c54c622c61630a71b18d14c61630a6318d1630b81c05318d8c568a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLULU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨93750000,125000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULLULLULUU row0_ULUUUULLULLULUL

end HeunSpectralTrees.Finite.High.Generated
