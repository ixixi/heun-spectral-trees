module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUULLUUU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨62500000,93750000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c7014e070163031a0a0c6170380a70380b1c18e0502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUULLUUL : Verified 1 ⟨⟨984374999,1020833333⟩,⟨62500000,93750000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2c684c6163422c686b8426b4358c2110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUULLUU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨62500000,93750000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUULULLUULLUUU row1_ULUULULLUULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUULLUL : Verified 1 ⟨⟨984374999,1020833333⟩,⟨62500000,93750000⟩,⟨500000000,625000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e22c70a6318510ea6b185071318c2816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUULLU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨62500000,93750000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUULULLUULLUU row1_ULUULULLUULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUULLL : Verified 1 ⟨⟨947916666,984374999⟩,⟨62500000,93750000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ad690c7107816e2711635318a88631358c283898c6840b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUULL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨62500000,93750000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULULLUULLU row1_ULUULULLUULLL

end HeunSpectralTrees.Finite.High.Generated
