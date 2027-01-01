module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULUUUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e2c627110c63711739b98c84c771631b1c8631b1cb9cd8c6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULUUUUL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ae610e61713884c57308730b1dc426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULUUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUULULUUUUU row1_ULUUUULUULULUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULUUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨171875000,187500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d0e06d7106b8834e63106b883730b89c43185cc21a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨171875000,187500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUULULUUUU row1_ULUUUULUULULUUUL

end HeunSpectralTrees.Finite.High.Generated
