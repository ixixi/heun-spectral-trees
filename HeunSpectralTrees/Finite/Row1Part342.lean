module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULULUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨93750000,109375000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1d72428d68630b84370b843185c21a7cf45082)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULULUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨93750000,109375000⟩,⟨687500000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6228c4630363035a1a71c9082)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULULUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨93750000,109375000⟩,⟨687500000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUULUULULUUU row1_ULUUUULLUULUULULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULULUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨93750000,109375000⟩,⟨625000000,687500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c48c6363181a7b8d02e39146303181b581ad0d3ee34416)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULULU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨93750000,109375000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUULUULULUU row1_ULUUUULLUULUULULUL

end HeunSpectralTrees.Finite.High.Generated
