module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLLLLUUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e2c6263110c626311639b18884c61713887138b1898c4422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLLLLUUUL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e710e6171b8884c616308630b89c422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLLLLUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULLLLLLUUUU row1_ULUUUULUUUULLLLLLUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLLLLUUL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac50c563084c56308630b9c426d686b18436b1843158c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLLLLUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULLLLLLUUU row1_ULUUUULUUUULLLLLLUUL

end HeunSpectralTrees.Finite.High.Generated
