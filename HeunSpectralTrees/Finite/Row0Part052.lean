module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UULLUULUULUUUU : Verified 0 ⟨⟨862500000,900000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ec634c63027132c763031a635c2138990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UULLUULUULUUUL : Verified 0 ⟨⟨862500000,900000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c2e37194c6163035e0a6c71971b18c0ca6318cb58e18c6d630530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UULLUULUULUUU : Verified 0 ⟨⟨862500000,900000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row0_UULLUULUULUUUU row0_UULLUULUULUUUL

set_option maxHeartbeats 20000000 in
theorem row0_UULLUULUULUUL : Verified 0 ⟨⟨862500000,900000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d6e1630b4d70b631b8d8c0ca0c7a631d1631d3d8c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UULLUULUULUU : Verified 0 ⟨⟨862500000,900000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row0_UULLUULUULUUU row0_UULLUULUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_UULLUULUULULU : Verified 0 ⟨⟨825000000,862500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4d70a0c70a6b18c6506c7a71319631d389c4c86)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UULLUULUULULL : Verified 0 ⟨⟨825000000,862500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac616ea638530e6397131e886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UULLUULUULUL : Verified 0 ⟨⟨825000000,862500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row0_UULLUULUULULU row0_UULLUULUULULL

set_option maxHeartbeats 20000000 in
theorem row0_UULLUULUULU : Verified 0 ⟨⟨825000000,900000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row0_UULLUULUULUU row0_UULLUULUULUL

set_option maxHeartbeats 20000000 in
theorem row0_UULLUULUULL : Verified 0 ⟨⟨825000000,900000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e34e078132c70a635a116c6381a631853631b1a18d0d318dc2c610990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UULLUULUUL : Verified 0 ⟨⟨825000000,900000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row0_UULLUULUULU row0_UULLUULUULL

end HeunSpectralTrees.Finite.High.Generated
