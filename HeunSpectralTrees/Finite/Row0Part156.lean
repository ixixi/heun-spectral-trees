module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULULLUUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨140625000,156250000⟩,⟨687500000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec634c7a2c63631a7b18d10e3631a63d1631b18d318d8c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULULLUUL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨140625000,156250000⟩,⟨625000000,687500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac614c617b0a0c5630a630b18d8506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULULLUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨140625000,156250000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULULUULULLUUU row0_ULUUUULULUULULLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULULLUL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨140625000,156250000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d6284d686b1426c6271163131888631388b1e98c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULULLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨140625000,156250000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULULUULULLUU row0_ULUUUULULUULULLUL

end HeunSpectralTrees.Finite.High.Generated
