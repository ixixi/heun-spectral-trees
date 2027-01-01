module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULULLUUU : Verified 1 ⟨⟨1102864583,1111979166⟩,⟨93750000,109375000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c616c61630b4c686b436b4358c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULULLUUL : Verified 1 ⟨⟨1093750000,1102864583⟩,⟨93750000,109375000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c606c6063434c5630863031a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULULLUU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,109375000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUULUULULLUUU row1_ULUUUULLUULUULULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULULLUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,109375000⟩,⟨687500000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634d6863185a2c636381a62b181b1818c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULULLU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,109375000⟩,⟨687500000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUULUULULLUU row1_ULUUUULLUULUULULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULULLLU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,109375000⟩,⟨625000000,687500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c563034c686b1422c62362385a6b18431818d0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULULLLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,109375000⟩,⟨625000000,687500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c684e063422e3631a634358c2110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULULLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,109375000⟩,⟨625000000,687500000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUULUULULLLU row1_ULUUUULLUULUULULLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULULL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,109375000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUULUULULLU row1_ULUUUULLUULUULULLL

end HeunSpectralTrees.Finite.High.Generated
