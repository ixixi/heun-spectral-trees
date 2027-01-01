module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLUULUUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c606c6863434e07036303181a2d686b426b4358a136303181b1a1ad0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLUULUUL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e06e063034c63631a2c60630363431a1a6381b1818c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLUULUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUULLUULUUU row0_ULUUUULUUUULLUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLUULULU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c606c6063034c6370381a2c60634363435a1a6303181b1818d0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLUULULL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c7034c63631a2e063036303181a631b1c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLUULUL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUULLUULULU row0_ULUUUULUUUULLUULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLUULU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUUUULLUULUU row0_ULUUUULUUUULLUULUL

end HeunSpectralTrees.Finite.High.Generated
