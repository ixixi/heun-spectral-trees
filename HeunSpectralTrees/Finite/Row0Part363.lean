module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLULULUUU : Verified 0 ⟨⟨825000000,862500000⟩,⟨31250000,62500000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d7084c6363181a2c701630b1c4263185b1818c2d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLULULUUL : Verified 0 ⟨⟨825000000,862500000⟩,⟨31250000,62500000⟩,⟨875000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18e04c71a2e0634271b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLULULUU : Verified 0 ⟨⟨825000000,862500000⟩,⟨31250000,62500000⟩,⟨875000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULLUULLULULUUU row0_ULLUULLULULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLULULUL : Verified 0 ⟨⟨825000000,862500000⟩,⟨31250000,62500000⟩,⟨750000000,875000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce22e27110c6a638d163185358c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLULULU : Verified 0 ⟨⟨825000000,862500000⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULLUULLULULUU row0_ULLUULLULULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLULULLU : Verified 0 ⟨⟨825000000,862500000⟩,⟨0,31250000⟩,⟨875000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c614c616380a0c630b638bac2638bac31c2d8c616102)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLULULLL : Verified 0 ⟨⟨825000000,862500000⟩,⟨0,31250000⟩,⟨750000000,875000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c620c6342630318c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLULULL : Verified 0 ⟨⟨825000000,862500000⟩,⟨0,31250000⟩,⟨750000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULLUULLULULLU row0_ULLUULLULULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLULUL : Verified 0 ⟨⟨825000000,862500000⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULLUULLULULU row0_ULLUULLULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLULLU : Verified 0 ⟨⟨862500000,900000000⟩,⟨0,62500000⟩,⟨500000000,750000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18e02e71071318c0814e070380b63531c283898c41c4c70205a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLULLL : Verified 0 ⟨⟨825000000,862500000⟩,⟨0,62500000⟩,⟨500000000,750000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0e0638814c70b6b1843185ce221a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLULL : Verified 0 ⟨⟨825000000,900000000⟩,⟨0,62500000⟩,⟨500000000,750000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULLUULLULLU row0_ULLUULLULLL

end HeunSpectralTrees.Finite.High.Generated
