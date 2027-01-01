module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLUUULUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨93750000,109375000⟩,⟨687500000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d4c622c60631a7031a110c606342630b1a116b4358c0d31a1ac50886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLUUULUUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨93750000,109375000⟩,⟨625000000,687500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e22c6a63110c6a63117031a13158c0886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLUUULUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨93750000,109375000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLULLUUULUUU row1_ULUUUULLULLUUULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLUUULUL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨93750000,109375000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e6c732e713738990e7163131888631388b1a98c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLUUULU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨93750000,109375000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLULLUUULUU row1_ULUUUULLULLUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLUUULL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨93750000,109375000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4e2616c63719639b1ac84c6273486b0b9c437389b9ccb898c4dc4c626420)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLUUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨93750000,109375000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLULLUUULU row1_ULUUUULLULLUUULL

end HeunSpectralTrees.Finite.High.Generated
