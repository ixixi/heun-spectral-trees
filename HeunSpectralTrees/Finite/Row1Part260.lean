module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULULLLUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨140625000,156250000⟩,⟨625000000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ec2e3794c6379631b18ca0c63631a71b18d16381b1818d0d318d8e06884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULULLLUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨140625000,156250000⟩,⟨625000000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac54c5630a0c7a63117b18d31e884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULULLLU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨140625000,156250000⟩,⟨625000000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULUULULLLUU row1_ULUUUULULUULULLLUL

end HeunSpectralTrees.Finite.High.Generated
