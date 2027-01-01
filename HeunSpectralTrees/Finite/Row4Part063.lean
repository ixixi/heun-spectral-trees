module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLLLUUU : Verified 4 ⟨⟨929687500,996093750⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ec562b4c562b63838b1c185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLLLUUL : Verified 4 ⟨⟨929687500,996093750⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ee2e07170318cb4e8741743a0b7318835c40b89ad41cc6205a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLLLUU : Verified 4 ⟨⟨929687500,996093750⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row4_UULUULLLLUUU row4_UULUULLLLUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLLLULU : Verified 4 ⟨⟨962890625,996093750⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d0e07116c62630b2e16308638831c0b70388ba1c4594)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLLLULL : Verified 4 ⟨⟨929687500,962890625⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c6c61630b4c6362b15a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLLLUL : Verified 4 ⟨⟨929687500,996093750⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row4_UULUULLLLULU row4_UULUULLLLULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLLLU : Verified 4 ⟨⟨929687500,996093750⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row4_UULUULLLLUU row4_UULUULLLLUL

end HeunSpectralTrees.Finite.High.Generated
