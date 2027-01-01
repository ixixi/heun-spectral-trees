module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULLUUUU : Verified 2 ⟨⟨1072265625,1089843750⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c6c630f63182c63635871b18c14d71863c17b18c3dc60a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULLUUUL : Verified 2 ⟨⟨1054687500,1072265625⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c0c602c7863414e07016303180a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULLUUU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULUULULLUUUU row2_UULUUULUULULLUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULLUUL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c0e02c6063014e06170380a2c71863c16b8c35c60a63431a0b5e18f0510)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULLUU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULUULULLUUU row2_UULUUULUULULLUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULLULUU : Verified 2 ⟨⟨1072265625,1089843750⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c6c630c6363182e36318631b1ac14c60630163431a0b6303180b1a18d05a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULLULUL : Verified 2 ⟨⟨1054687500,1072265625⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18d4e371a0c63086b8c22c686b18c263431c6112)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULLULU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULUULULLULUU row2_UULUUULUULULLULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULLULLU : Verified 2 ⟨⟨1072265625,1089843750⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18d2c7190c606bc14c6170380b6b43181c05a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULLULLL : Verified 2 ⟨⟨1054687500,1072265625⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c4c620c6063022c60630270318112)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULLULL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULUULULLULLU row2_UULUUULUULULLULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULLUL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULUULULLULU row2_UULUUULUULULLULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULLU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULUULULLUU row2_UULUUULUULULLUL

end HeunSpectralTrees.Finite.High.Generated
