module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLULUUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨156250000,187500000⟩,⟨687500000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac54c61630a0c5630a630b18506d686b1426b14358c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLULUUL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨156250000,187500000⟩,⟨687500000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4d6a0d6a6b1506c60634263031a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLULUU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨156250000,187500000⟩,⟨687500000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULULULLULUUU row0_ULUUUULULULLULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLULUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨156250000,187500000⟩,⟨625000000,687500000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c604c6063426c702638132c686b426b4358a1363031a131818d0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLULU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULULULLULUU row0_ULUUUULULULLULUL

end HeunSpectralTrees.Finite.High.Generated
