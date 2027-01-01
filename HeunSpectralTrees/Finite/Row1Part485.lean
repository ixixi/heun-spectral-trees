module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLLULUUU : Verified 1 ⟨⟨911458333,947916666⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0e02e0616d71063816b8831c0b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLLULUUL : Verified 1 ⟨⟨911458333,947916666⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c6a0e063032d71371318986b89b89c4c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLLULUU : Verified 1 ⟨⟨911458333,947916666⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row1_ULUULLLLULUUU row1_ULUULLLLULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLLULUL : Verified 1 ⟨⟨875000000,911458333⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e0c632c63635871b18c14c68630b6b184381c05a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLLULU : Verified 1 ⟨⟨875000000,947916666⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULLLLULUU row1_ULUULLLLULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLLULL : Verified 1 ⟨⟨875000000,947916666⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c614e31a2c5634318ca7b158ad10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLLUL : Verified 1 ⟨⟨875000000,947916666⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row1_ULUULLLLULU row1_ULUULLLLULL

end HeunSpectralTrees.Finite.High.Generated
