module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUULUUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c63614c61630a0c6862b422c63630263117bd3188862b153158a814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUULUUL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2e3614c61630a0d62a62b1502c6361631b0a630b185062b1853158a814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUULUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row3_UULUUULUUULUUU row3_UULUUULUUULUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUULULU : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac54c5630a0e63102c62711631b8131888631358a814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUULULL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac54c61630a0e263502c61630a630b818506353158a814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUULUL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row3_UULUUULUUULULU row3_UULUUULUUULULL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUULU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row3_UULUUULUUULUU row3_UULUUULUUULUL

end HeunSpectralTrees.Finite.High.Generated
