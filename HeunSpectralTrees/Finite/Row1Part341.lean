module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULUULUU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨109375000,125000000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c56e063034c636315a2c686343634358a1a703181b1a18d0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULUULUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨109375000,125000000⟩,⟨687500000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634c63631a2c703703181a631b1c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULUULU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨109375000,125000000⟩,⟨687500000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUULUULUULUU row1_ULUUUULLUULUULUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULUULL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨109375000,125000000⟩,⟨625000000,687500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac634c7a2c63631a71b18d10c63631a7b18d16315b818c0d318d8c56886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULUUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨109375000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUULUULUULU row1_ULUUUULLUULUULUULL

end HeunSpectralTrees.Finite.High.Generated
