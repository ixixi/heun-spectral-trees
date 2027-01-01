module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLLUUUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨171875000,187500000⟩,⟨812500000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e2c62716c62631163813188b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLLUUUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨156250000,171875000⟩,⟨812500000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c7026c6263132e0630263031a1363813818c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLLUUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨156250000,187500000⟩,⟨812500000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUULLLLUUUUU row1_ULUUUULUUULLLLUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLLUUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨156250000,187500000⟩,⟨750000000,812500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4c626e7132c6263813631318990e61730b6b15389c582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLLUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULLLLUUUU row1_ULUUUULUUULLLLUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLLUUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4e22f7a63d10c6a6b1502e7373996313189b89c4c8630b185b985cc2c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLLUU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULLLLUUU row1_ULUUUULUUULLLLUUL

end HeunSpectralTrees.Finite.High.Generated
