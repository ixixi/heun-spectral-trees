module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLLUU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c72c616b63190d686343634381962b18438185b58a18c0c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLLULU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨375000000,500000000⟩,⟨625000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e20d63086c617106b1432c6a635063531a8363531a831858d4190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLLULL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨375000000,500000000⟩,⟨500000000,625000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c6c632e271363038190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLLUL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULULLLULU row0_ULUUULULLLULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLLU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULULLLUU row0_ULUUULULLLUL

end HeunSpectralTrees.Finite.High.Generated
