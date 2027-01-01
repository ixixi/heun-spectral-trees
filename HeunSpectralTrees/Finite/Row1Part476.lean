module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULUULUUU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4d630a0c6263d02d62a62b1850635358c6816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULUULUUL : Verified 1 ⟨⟨984374999,1020833333⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c4c620e27102e263107138816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULUULUU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row1_ULUULLULUULUUU row1_ULUULLULUULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULUULUL : Verified 1 ⟨⟨947916666,984374999⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e0c702d7063416e26310713188163131a83898c40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULUULU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULLULUULUU row1_ULUULLULUULUL

end HeunSpectralTrees.Finite.High.Generated
