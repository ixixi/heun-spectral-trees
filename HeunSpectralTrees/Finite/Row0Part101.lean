module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUUULUUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨203125000,218750000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c634f7a2c63631a631b18d10c63631a63131899631b81c0d31898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUUULUUL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨203125000,218750000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec2f794f797bca0e7137399631b18d389c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUUULUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨203125000,218750000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUULUUULUUU row0_ULUUUULUUULUUULUUL

end HeunSpectralTrees.Finite.High.Generated
