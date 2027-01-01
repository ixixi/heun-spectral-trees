module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLLLULU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ef4c7a2e3631a7b8d10e3631a713899631b1c0d31898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLLLULL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c6c634f71a2c63631a631b18d10c63631a631b18d16381b18c0d318d8e06884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLLLUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUULLLLLULU row1_ULUUUULUUULLLLLULL

end HeunSpectralTrees.Finite.High.Generated
