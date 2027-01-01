module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULLLULUU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨109375000,125000000⟩,⟨812500000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c7026c63631a2c6263031813638131818c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULLLULUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨109375000,125000000⟩,⟨750000000,812500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634e3631a2c6263813631b1c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULLLULU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUUUULLLULUU row1_ULUUUULLUUUULLLULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULLLULL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c63137b8d10c7137b8d163189b98c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULLLUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUUUULLLULU row1_ULUUUULLUUUULLLULL

end HeunSpectralTrees.Finite.High.Generated
