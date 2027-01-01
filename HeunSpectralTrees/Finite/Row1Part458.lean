module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULULUU : Verified 1 ⟨⟨875000000,947916666⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ec2d786394c63639631b58c318ca0c70271163bd8e1318e886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULULULU : Verified 1 ⟨⟨875000000,947916666⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c50c61713884e06b18422c6a6b150631388bd8c698f4426b883985c4f2110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULULULLU : Verified 1 ⟨⟨911458333,947916666⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d4d630a0c61630a7b18d31e884c7635062b15b1898c4c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULULULLL : Verified 1 ⟨⟨875000000,911458333⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac610c6a6b18504c6863b18c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULULULL : Verified 1 ⟨⟨875000000,947916666⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULULULULLU row1_ULUULULULULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULULUL : Verified 1 ⟨⟨875000000,947916666⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUULULULULU row1_ULUULULULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULULU : Verified 1 ⟨⟨875000000,947916666⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUULULULUU row1_ULUULULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULULL : Verified 1 ⟨⟨875000000,947916666⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c614c62a6c56314380a62b18a18e530e06314273a832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULUL : Verified 1 ⟨⟨875000000,947916666⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUULULULU row1_ULUULULULL

end HeunSpectralTrees.Finite.High.Generated
