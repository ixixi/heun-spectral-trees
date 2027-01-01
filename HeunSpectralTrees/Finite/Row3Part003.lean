module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUUULULLU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e2e16c606394c6263116380b631b18ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUUULULLLU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c604c7863c22c627038116e6306313188163035c0b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUUULULLLL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e07022c6263116c7073181703180b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUUULULLL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 0 row3_UUULLUUULULLLU row3_UUULLUUULULLLL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUUULULL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row3_UUULLUUULULLU row3_UUULLUUULULLL

end HeunSpectralTrees.Finite.High.Generated
