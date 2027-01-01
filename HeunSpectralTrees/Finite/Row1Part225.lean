module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLLLUULUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d684c686b422d6308630b18426b1843158c2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLLLUULUL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c0c604e063022c686b4263031a116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLLLUULU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULLLLLUULUU row1_ULUUUULUUULLLLLUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLLLUULL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,140625000⟩,⟨750000000,812500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e06e063034c70363181a2c6063427031811634358a131a1ad08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLLLUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULLLLLUULU row1_ULUUUULUUULLLLLUULL

end HeunSpectralTrees.Finite.High.Generated
