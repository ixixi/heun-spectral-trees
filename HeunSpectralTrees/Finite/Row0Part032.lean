module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLLULU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c6c632c6262b6313190d630863036b431963131a835a1b1858c418c0c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLLULLUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨500000000,625000000⟩,⟨625000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec634c636b5a0e2713635318982d630a6b18506b5b58e816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLLULLUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨500000000,625000000⟩,⟨625000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18f4d631a0d6b713582c6a6350631b58c16)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLLULLU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨500000000,625000000⟩,⟨625000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row0_UUULUULLLULLUU row0_UUULUULLLULLUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLLULLL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨500000000,625000000⟩,⟨500000000,625000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c634c632c6263196c63426318d163181318c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLLULL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row0_UUULUULLLULLU row0_UUULUULLLULLL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLLUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row0_UUULUULLLULU row0_UUULUULLLULL

end HeunSpectralTrees.Finite.High.Generated
