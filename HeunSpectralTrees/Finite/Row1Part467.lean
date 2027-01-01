module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLULUUUU : Verified 1 ⟨⟨911458333,947916666⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4e2c62a63110c63426318d1634358a1318d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLULUUUL : Verified 1 ⟨⟨911458333,947916666⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac54c5630a0c71a63d163031a138d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLULUUU : Verified 1 ⟨⟨911458333,947916666⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUULULLULUUUU row1_ULUULULLULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLULUULU : Verified 1 ⟨⟨911458333,947916666⟩,⟨62500000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e04c7022c60634263031a110c616342630b1c050630b1a131a1ac610816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLULUULL : Verified 1 ⟨⟨911458333,947916666⟩,⟨62500000,93750000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e22c6263110e26318507131c0816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLULUUL : Verified 1 ⟨⟨911458333,947916666⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUULULLULUULU row1_ULUULULLULUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLULUU : Verified 1 ⟨⟨911458333,947916666⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUULULLULUUU row1_ULUULULLULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLULULU : Verified 1 ⟨⟨875000000,911458333⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac6a0e7163138884c56b087138b189c4426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLULULL : Verified 1 ⟨⟨875000000,911458333⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac610c7063816e71631318887131a83898d40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLULUL : Verified 1 ⟨⟨875000000,911458333⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUULULLULULU row1_ULUULULLULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLULU : Verified 1 ⟨⟨875000000,947916666⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULULLULUU row1_ULUULULLULUL

end HeunSpectralTrees.Finite.High.Generated
