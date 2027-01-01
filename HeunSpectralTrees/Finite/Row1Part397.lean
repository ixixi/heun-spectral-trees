module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULLUUU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c6d6863034c6363031a2c6162b630380b185a7031b1a1c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULLUULU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c610d6286c61631063432e7171388630b9843730b9c43158c2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULLUULL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c686d6863032c6163086b143630b18435a194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULLUUL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULULLUULU row1_ULUUULULLUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULLUU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULULLUUU row1_ULUUULULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULLUL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ef2c636390e06363196343181b181c0c84c617b0863bcb58d8e426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULLU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULULLUU row1_ULUUULULLUL

end HeunSpectralTrees.Finite.High.Generated
