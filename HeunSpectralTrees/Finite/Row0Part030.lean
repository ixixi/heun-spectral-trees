module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLULLLLUU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨500000000,625000000⟩,⟨875000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18f4e632c63a713190e2711630b71388b18582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLULLLLUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨500000000,625000000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622e27116c62631171388b0c626311713188b630b18531898c4582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLULLLLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨500000000,625000000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row0_UUULUULLULLLLUU row0_UUULUULLULLLLUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLULLLLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨500000000,625000000⟩,⟨750000000,875000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c616c6263130c6a713635318982f7963b1c86b1b185ac16)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLULLLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row0_UUULUULLULLLLU row0_UUULUULLULLLLL

end HeunSpectralTrees.Finite.High.Generated
