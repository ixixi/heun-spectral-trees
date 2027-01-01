module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLULUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨62500000,125000000⟩,⟨625000000,750000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ad4d70a0d630a6b18502c626311631318c088630b81e53185c6e32816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLULUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨62500000,125000000⟩,⟨500000000,625000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c620c63022d6a6b1850634358c2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLULU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULULULULLULUU row0_ULULULULLULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLULLU : Verified 0 ⟨⟨975000000,1012500000⟩,⟨62500000,125000000⟩,⟨625000000,750000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4c6a0c6a63502d630a630b18506b18531858c2816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLULLL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨62500000,125000000⟩,⟨500000000,625000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18e04e263506c62631a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLULL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULULULULLULLU row0_ULULULULLULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLUL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULULULULLULU row0_ULULULULLULL

end HeunSpectralTrees.Finite.High.Generated
