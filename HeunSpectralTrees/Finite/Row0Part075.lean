module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUUULULU : Verified 0 ⟨⟨1190625000,1200000000⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1cc0e2604c616308730b9c422e606390a730b9c4389c5ce22116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUUULULL : Verified 0 ⟨⟨1181250000,1190625000⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c620e6163504c616310738b5a826c56308630b184262b1843185cc2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUUULUL : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUULUUUULULU row0_ULUUUULUUUULUUUULULL

end HeunSpectralTrees.Finite.High.Generated
