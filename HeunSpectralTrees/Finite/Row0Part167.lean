module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLLUUUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,187500000⟩,⟨562500000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ae0c61784d686b18422c6178630b18c26b143158c2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLLUUUL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,187500000⟩,⟨562500000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d684d686b18426c60634263031a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLLUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨156250000,187500000⟩,⟨562500000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULULULLLUUUU row0_ULUUUULULULLLUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLLUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨156250000,187500000⟩,⟨500000000,562500000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c604e063426c62638132c46b027031a1163035813818d08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLLUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨156250000,187500000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULULULLLUUU row0_ULUUUULULULLLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLLUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18d68c62262318132f39a10d73463035813581c2e09979c4d084)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLLU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULULULLLUU row0_ULUUUULULULLLUL

end HeunSpectralTrees.Finite.High.Generated
