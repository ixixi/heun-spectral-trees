module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUUULLUU : Verified 4 ⟨⟨929687500,996093750⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c0c6c74c6070263132c6063631a6b431b1818d10c663163318886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUUULLUL : Verified 4 ⟨⟨929687500,996093750⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c6c604c6363a2e063631a63031b18d10c663163131886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUUULLU : Verified 4 ⟨⟨929687500,996093750⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row4_UUULLUUULLUU row4_UUULLUUULLUL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUUULLLUU : Verified 4 ⟨⟨929687500,996093750⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1cc72c614c76331963b1ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUUULLLUL : Verified 4 ⟨⟨929687500,996093750⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c4c682c616e06341630b4c62631b81163135c0b6b8381b198c418d0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUUULLLU : Verified 4 ⟨⟨929687500,996093750⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row4_UUULLUUULLLUU row4_UUULLUUULLLUL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUUULLLL : Verified 4 ⟨⟨929687500,996093750⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18ec632c763194e263631389963031b1a18ca0c62631163b1cb1c0506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUUULLL : Verified 4 ⟨⟨929687500,996093750⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row4_UUULLUUULLLU row4_UUULLUUULLLL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUUULL : Verified 4 ⟨⟨929687500,996093750⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row4_UUULLUUULLU row4_UUULLUUULLL

end HeunSpectralTrees.Finite.High.Generated
