module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUULULUULUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c620e702c62631073814e7063017383180a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULULUULUL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce20c702e2631073814c56308630b18422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULULUULU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 0 row3_UULUULULUULUU row3_UULUULULUULUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULULUULLU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c620c66302c67073814d6b6b586b5b5ac22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULULUULLL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2e710e71633884d636b586b1b5ac22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULULUULL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row3_UULUULULUULLU row3_UULUULULUULLL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULULUUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row3_UULUULULUULU row3_UULUULULUULL

end HeunSpectralTrees.Finite.High.Generated
