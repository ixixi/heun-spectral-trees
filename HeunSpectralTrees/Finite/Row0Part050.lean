module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULLLU : Verified 0 ⟨⟨900000000,1050000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac60614c56303b80a0e2a631502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULLLLUU : Verified 0 ⟨⟨900000000,1050000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c76386303194c7963431b1a18ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULLLLUL : Verified 0 ⟨⟨900000000,1050000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c606c607bc16303d8e0b6b8c31ef08b5c218c6c630584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULLLLU : Verified 0 ⟨⟨900000000,1050000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row0_UUULLLLUU row0_UUULLLLUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULLLLL : Verified 0 ⟨⟨900000000,1050000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0d7086c630270381963435e0b635e131818d0cb858c218ec70584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULLLL : Verified 0 ⟨⟨900000000,1050000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row0_UUULLLLU row0_UUULLLLL

set_option maxHeartbeats 20000000 in
theorem row0_UUULLL : Verified 0 ⟨⟨900000000,1050000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row0_UUULLLU row0_UUULLLL

set_option maxHeartbeats 20000000 in
theorem row0_UULU : Verified 0 ⟨⟨600000000,900000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c6284c602e063830b89858c2738810)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UULLUUUU : Verified 0 ⟨⟨750000000,900000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e0c602c6c6302738162b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UULLUUUL : Verified 0 ⟨⟨750000000,900000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18d0c56b84e0631422c6863630b1b89858c26314358c218d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UULLUUU : Verified 0 ⟨⟨750000000,900000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_UULLUUUU row0_UULLUUUL

end HeunSpectralTrees.Finite.High.Generated
