module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLLLUU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e07014e2616c616303180a7138b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLLLUL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ec72c60636303194c763963431b1818ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLLLU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row0_UUULUULLLLUU row0_UUULUULLLLUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLLLLUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c632c6863036b8c31a194c763963b1c31818ca6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLLLLUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c636318630318194c797b1c31d8e0a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLLLLU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row0_UUULUULLLLLUU row0_UUULUULLLLLUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLLLLLU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c632e07016c6a6350631b18c1630b8831d8e0b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLLLLLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c616c636318631b18c16b435e0b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLLLLL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row0_UUULUULLLLLLU row0_UUULUULLLLLLL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLLLL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row0_UUULUULLLLLU row0_UUULUULLLLLL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLLL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row0_UUULUULLLLU row0_UUULUULLLLL

end HeunSpectralTrees.Finite.High.Generated
