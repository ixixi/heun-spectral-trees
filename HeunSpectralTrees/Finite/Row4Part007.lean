module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLUUUUUUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩,⟨187500000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2d763390d63084)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLUUUUUUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩,⟨125000000,187500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ae2c616f70a6313631b1a13858990c76b963131b8589ac84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLUUUUUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 3 row4_UUULLLUUUUUUU row4_UUULLLUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLUUUUUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1cc72e26b6313990d6396331b1898c84e30718170380a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLUUUUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row4_UUULLLUUUUUU row4_UUULLLUUUUUL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLUUUUL : Verified 4 ⟨⟨929687500,996093750⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c684c626c616b6b18426b132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLUUUU : Verified 4 ⟨⟨929687500,1062500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 0 row4_UUULLLUUUUU row4_UUULLLUUUUL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLUUULU : Verified 4 ⟨⟨929687500,1062500000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩,⟨187500000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x1c4d6b731b89cca0d6a78531d29b18e98d6a058c4f622d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLUUULL : Verified 4 ⟨⟨929687500,1062500000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩,⟨125000000,187500000⟩⟩ := by
  apply Verified.packed (fuel := 10) (bits := 0x1c6d638539c4584d7cb6b1be58c6f18298e04d6b1d02c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLUUUL : Verified 4 ⟨⟨929687500,1062500000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 3 row4_UUULLLUUULU row4_UUULLLUUULL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLUUU : Verified 4 ⟨⟨929687500,1062500000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row4_UUULLLUUUU row4_UUULLLUUUL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLUULUUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c620c73182c63106358c14e074170380a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLUULUUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ad630f107032c763131863b1898c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLUULUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row4_UUULLLUULUUU row4_UUULLLUULUUL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLUULUL : Verified 4 ⟨⟨929687500,996093750⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18ed63084d630a63132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLUULU : Verified 4 ⟨⟨929687500,1062500000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 0 row4_UUULLLUULUU row4_UUULLLUULUL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLUULL : Verified 4 ⟨⟨929687500,1062500000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ed6b2d630b85a75bd8c65cc72d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLUUL : Verified 4 ⟨⟨929687500,1062500000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row4_UUULLLUULU row4_UUULLLUULL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLUU : Verified 4 ⟨⟨929687500,1062500000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row4_UUULLLUUU row4_UUULLLUUL

end HeunSpectralTrees.Finite.High.Generated
