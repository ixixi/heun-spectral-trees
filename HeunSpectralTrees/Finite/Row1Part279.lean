module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULLULLUU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18d4d62a0c6a6b1506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULLULLUL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ae0614c63027116c68616b1431a0a634358a1318d08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULLULLU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULULLULLUU row1_ULUUUULULLULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULLULLL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1af614d62a7138b0e06b1422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULLULL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULULLULLU row1_ULUUUULULLULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULLLUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6e07034c63a2c62862bd8426314315cc2137031a131c0994)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULLLUL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c634c72d7863b18c263138994)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULLLU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULLLUU row1_ULUUUULULLLUL

end HeunSpectralTrees.Finite.High.Generated
