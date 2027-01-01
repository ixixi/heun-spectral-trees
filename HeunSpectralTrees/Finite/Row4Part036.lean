module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUULLUL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622e86388163184318c40a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUULLL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨0,31250000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 13) (bits := 0x1c2e16380a6b858e129b89e229cd6b85063535c4c7422c26402)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULUUUUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1a8d606c616b034d6070b436a3581a2e371a631b8d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULUUUUL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨62500000,93750000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac616d6b034e16b0370b581a2d70a71b8d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULUUUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨62500000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULLULUUUUU row4_UULUUULLULUUUUL

end HeunSpectralTrees.Finite.High.Generated
