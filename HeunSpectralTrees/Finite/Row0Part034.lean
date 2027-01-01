module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULULUU : Verified 0 ⟨⟨900000000,1050000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c7004e27102c56e062b1426311162b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULULU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c2e610c606d62872c63026311631d3188862b14363030b89843194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULULL : Verified 0 ⟨⟨900000000,975000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ac610c6c6072c6263016b631388b158630b1843194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULUL : Verified 0 ⟨⟨900000000,1050000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_UUULULULU row0_UUULULULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULU : Verified 0 ⟨⟨900000000,1050000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_UUULULUU row0_UUULULUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUUUUU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c74c63a0e2771382c616c63a6350713b9c1630b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUUUUL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c604c6263502e0616c60630263035a1163030b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUUUU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row0_UUULULLUUUUU row0_UUULULLUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUUUL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c602d6e271162b0e2711637131cb182)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUUU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row0_UUULULLUUUU row0_UUULULLUUUL

end HeunSpectralTrees.Finite.High.Generated
