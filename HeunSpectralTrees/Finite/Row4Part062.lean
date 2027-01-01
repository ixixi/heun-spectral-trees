module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLLULUU : Verified 4 ⟨⟨962890625,996093750⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18e37182c71b8c14e170870b84270b1c5b858c62c31898c2d8cc616116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLLULUL : Verified 4 ⟨⟨929687500,962890625⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c7032c70b8c14e63106b842634358c21b9c58c4c616116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLLULU : Verified 4 ⟨⟨929687500,996093750⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 0 row4_UULUULLLULUU row4_UULUULLLULUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLLULL : Verified 4 ⟨⟨929687500,996093750⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c622c631318810)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLLUL : Verified 4 ⟨⟨929687500,996093750⟩,⟨0,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row4_UULUULLLULU row4_UULUULLLULL

end HeunSpectralTrees.Finite.High.Generated
