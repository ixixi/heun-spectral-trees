module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUUULUUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨203125000,218750000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec634c622f631a63d10f631a63117b18d31e886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUUULUUUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨203125000,218750000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4e22c627110c6271163138886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUUULUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨203125000,218750000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULUUULUUUU row1_ULUUUULUUULUUULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUUULUUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨203125000,218750000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4e2c62710e2716313886c6271163181318886381388b818c698c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUUULUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨203125000,218750000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULUUULUUU row1_ULUUUULUUULUUULUUL

end HeunSpectralTrees.Finite.High.Generated
