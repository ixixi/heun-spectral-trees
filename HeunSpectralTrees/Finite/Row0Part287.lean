module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULLUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac610c6363084d71871b18c22c616308630b8de427b18c318d8d6116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULLUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c604c63022e063142631a116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULLUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLLULLUUU row0_ULUUULLLULLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULLULUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac610c6163084c616308630b1818c0426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULLULUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac616c61630b4e1630b630b81c05a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULLULU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLLULLULUU row0_ULUUULLLULLULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULLULL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c684e063422d6862b1842634358c2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULLUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLLULLULU row0_ULUUULLLULLULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULLU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLLULLUU row0_ULUUULLLULLUL

end HeunSpectralTrees.Finite.High.Generated
