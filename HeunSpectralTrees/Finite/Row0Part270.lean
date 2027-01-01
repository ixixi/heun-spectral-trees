module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULLULUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ef2e37190e371971b8c84c6b6b18586b185b858c2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULLULUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c610c6173c84f6318631b1ac22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULLULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLUULLULUU row0_ULUUULLUULLULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULLULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d63084c606b8c22c616308630b1e42631b18c318d8d6114)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULLUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLUULLULU row0_ULUUULLUULLULL

end HeunSpectralTrees.Finite.High.Generated
