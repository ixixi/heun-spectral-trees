module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLLLUUUU : Verified 1 ⟨⟨911458333,947916666⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d4e27110c62631163131c0884c6a6b1850630b18531c698e34422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLLLUUUL : Verified 1 ⟨⟨911458333,947916666⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c6a0e263502c6a7138886b18531858c2814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLLLUUU : Verified 1 ⟨⟨911458333,947916666⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULUULLLLLUUUU row1_ULUULLLLLUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLLLUUL : Verified 1 ⟨⟨875000000,911458333⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d0c682e163107131a814d6308630b9c4426b8831a9ac614116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLLLUU : Verified 1 ⟨⟨875000000,947916666⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULLLLLUUU row1_ULUULLLLLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLLLULU : Verified 1 ⟨⟨911458333,947916666⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c602e17884d630b630b1c5863131c68b189c6e34422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLLLULL : Verified 1 ⟨⟨875000000,911458333⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0d7084e2638586388b98c4422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLLLUL : Verified 1 ⟨⟨875000000,947916666⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULLLLLULU row1_ULUULLLLLULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLLLU : Verified 1 ⟨⟨875000000,947916666⟩,⟨0,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULUULLLLLUU row1_ULUULLLLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLLLL : Verified 1 ⟨⟨875000000,947916666⟩,⟨0,125000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18f014e17038d8d60a0eb630b8185a70b185b1a18d05ae20d7102d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLLLL : Verified 1 ⟨⟨875000000,947916666⟩,⟨0,125000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUULLLLLU row1_ULUULLLLLL

end HeunSpectralTrees.Finite.High.Generated
