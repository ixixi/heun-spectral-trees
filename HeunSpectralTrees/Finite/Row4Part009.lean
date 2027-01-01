module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLULUULU : Verified 4 ⟨⟨929687500,996093750⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ad630e17b1c84c70878436b1b1c45c2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLULUULL : Verified 4 ⟨⟨929687500,996093750⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c2e16d6b638b18584e8784370b89c44385cc6221a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLULUUL : Verified 4 ⟨⟨929687500,996093750⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row4_UUULLLULUULU row4_UUULLLULUULL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLULUL : Verified 4 ⟨⟨929687500,1062500000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 10) (bits := 0x1e16e16385b5e14c86b8cb5ae169c794d7be0a6434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLULLUUUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1af2c7a7b1d10c636b1963b18d31898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLULLUUUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1cf2c7a6b18d10e26b713899631b185ad3858d09ae14c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLULLUUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row4_UUULLLULLUUUU row4_UUULLLULLUUUL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLULLUUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x18c2e27510f10638816c6263516b88b630b18535a9b18dae109c2c614c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLULLUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row4_UUULLLULLUUU row4_UUULLLULLUUL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLULLUL : Verified 4 ⟨⟨929687500,996093750⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ad6d630863434e870bd8e42630b58c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLULLU : Verified 4 ⟨⟨929687500,1062500000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row4_UUULLLULLUU row4_UUULLLULLUL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLULLL : Verified 4 ⟨⟨929687500,1062500000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c2c796b185b18dc614c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLULL : Verified 4 ⟨⟨929687500,1062500000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row4_UUULLLULLU row4_UUULLLULLL

end HeunSpectralTrees.Finite.High.Generated
