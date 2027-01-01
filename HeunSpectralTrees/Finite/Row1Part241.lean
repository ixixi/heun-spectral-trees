module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLUUUUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c4e2c61630b0c61630b730b98584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLUUUUUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c622e7373990e7363996313189b89c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLUUUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUULLLUUUUUU row1_ULUUUULUULLLUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLUUUUL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc2c62710c62711631b18884c57308730b89c422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLUUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUULLLUUUUU row1_ULUUUULUULLLUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLUUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ae20c682c6173086b8814c6a713887318817138b1cd8c4431a9ce20a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUULLLUUUU row1_ULUUUULUULLLUUUL

end HeunSpectralTrees.Finite.High.Generated
