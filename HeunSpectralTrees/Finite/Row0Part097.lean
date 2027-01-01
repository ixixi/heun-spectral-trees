module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLLUUUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac606c6363584c6370381a2c6373886b435a1a6303181b1818d0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLLUUUL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c63034c63631a2e0630363031a1a6381b818c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLLUUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUUUULLLLUUUU row0_ULUUUULUUUULLLLUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLLUULU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨140625000,156250000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c62b4c63631a2c562b631b18c2631b1c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLLUULL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨140625000,156250000⟩,⟨750000000,812500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634c63631a2c636381a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLLUUL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨140625000,156250000⟩,⟨750000000,812500000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUUUULLLLUULU row0_ULUUUULUUUULLLLUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLLUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUULLLLUUU row0_ULUUUULUUUULLLLUUL

end HeunSpectralTrees.Finite.High.Generated
