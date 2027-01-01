module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUUULUUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d706c6863432e631071318836b435c194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUUULUUL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c686c6063032d686b43630318194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUUULUU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLUUUUUULUUU row0_ULUUULLUUUUUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUUULULU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c626c6263130e71371318982c61630b630b98586313189b1898c2c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUUULULL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ae6d63130d686b432d630b630b18586b89b898c4c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUUULUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLUUUUUULULU row0_ULUUULLUUUUUULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUUULU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLUUUUUULUU row0_ULUUULLUUUUUULUL

end HeunSpectralTrees.Finite.High.Generated
