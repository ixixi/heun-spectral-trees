module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULULLUU : Verified 4 ⟨⟨929687500,996093750⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c74e2f61617030b185b58ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULULLULUU : Verified 4 ⟨⟨962890625,996093750⟩,⟨156250000,187500000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c0c6c632d6363138986383a194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULULLULUL : Verified 4 ⟨⟨962890625,996093750⟩,⟨125000000,156250000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18ec61630b0f6b582c62730b62b1853189c45871315b18a9c4e2c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULULLULU : Verified 4 ⟨⟨962890625,996093750⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULULLULUU row4_UULUUULULLULUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULULLULL : Verified 4 ⟨⟨929687500,962890625⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ec2c6318631c14d631bca2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULULLUL : Verified 4 ⟨⟨929687500,996093750⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row4_UULUUULULLULU row4_UULUUULULLULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULULLU : Verified 4 ⟨⟨929687500,996093750⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULULLUU row4_UULUUULULLUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULULLLU : Verified 4 ⟨⟨929687500,996093750⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c5634e3a2c6162b6396b9843c1c45ba18aca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULULLLLUU : Verified 4 ⟨⟨962890625,996093750⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c4c626d630a62b18530e2713635318a982e6310638817318831c40b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULULLLLUL : Verified 4 ⟨⟨962890625,996093750⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c6e27130f7131582e87017030b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULULLLLU : Verified 4 ⟨⟨962890625,996093750⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row4_UULUUULULLLLUU row4_UULUUULULLLLUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULULLLLL : Verified 4 ⟨⟨929687500,962890625⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c610d63186b18c14c6363143185a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULULLLL : Verified 4 ⟨⟨929687500,996093750⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row4_UULUUULULLLLU row4_UULUUULULLLLL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULULLL : Verified 4 ⟨⟨929687500,996093750⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULULLLU row4_UULUUULULLLL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULULL : Verified 4 ⟨⟨929687500,996093750⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row4_UULUUULULLU row4_UULUUULULLL

end HeunSpectralTrees.Finite.High.Generated
