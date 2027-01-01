module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUUUUUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨218750000,250000000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e2c62710e2716313886c616308630380b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUUUUUUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨218750000,250000000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc2e2710e61713886e7106b8832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUUUUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨218750000,250000000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULUUUUUUU row1_ULUUUULUUULUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUUUUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨218750000,250000000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c620e263106c6863432c6a7308730b9843631318990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUUUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULUUUUUU row1_ULUUUULUUULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUUUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨218750000,250000000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ec634c632c62631363190c6263137131963181318c09b189c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨218750000,250000000⟩,⟨750000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULUUUUU row1_ULUUUULUUULUUUUL

end HeunSpectralTrees.Finite.High.Generated
