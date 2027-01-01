module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLULUUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce6c732e2631371318990e26313738996313189b1898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLULUUUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c7363990c73639973189b9c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLULUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUULLLULUUUU row1_ULUUUULUULLLULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLULUUL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ee2c637190e3719631b18c84c63711631b18c8631b18cb9cd8e6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLULUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUULLLULUUU row1_ULUUUULUULLLULUUL

end HeunSpectralTrees.Finite.High.Generated
