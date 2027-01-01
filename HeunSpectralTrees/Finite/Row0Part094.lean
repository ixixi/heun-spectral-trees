module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLUULUU : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c606c6363584c703703181a2c686b426b435a136303181b1a18d0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLUULUL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e06e063034c636381a2c60630263031a136381b818c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLUULU : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUUUULLLUULUU row0_ULUUUULUUUULLLUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLUULLU : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6e07034c63631a2c606303631b1ac2631b818c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLUULLL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634c63631a2c703703181a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLUULL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUUUULLLUULLU row0_ULUUUULUUUULLLUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLUUL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUULLLUULU row0_ULUUUULUUUULLLUULL

end HeunSpectralTrees.Finite.High.Generated
