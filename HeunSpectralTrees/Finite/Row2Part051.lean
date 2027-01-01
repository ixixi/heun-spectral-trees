module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUULUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x1c8f171870b022f1b8d1463189b98c4cb8d8e643858c4c622dee32116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUULULUUU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c616c6163180b2c631170b853581ac08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUULULUUL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0c616c626313188b2e6311623853581ac08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUULULUU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row2_UULUULLUULULUUU row2_UULUULLUULULUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUULULUL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c2c0c70b6318582c60606385bc2c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUULULU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULLUULULUU row2_UULUULLUULULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUULULL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ac0d604c70b6385862385a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUULUL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row2_UULUULLUULULU row2_UULUULLUULULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUULU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 0 row2_UULUULLUULUU row2_UULUULLUULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUULL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1e311428)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨0,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULLUULU row2_UULUULLUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULUUUUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c54d62a0c63022c617b08631b0b18de426b43158a114)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULUUUUL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c0c684e22d62862b18427031a114)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULUUUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 0 row2_UULUULLULUUUUU row2_UULUULLULUUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULUUULU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18d4d62a0c63022c5630a630b18506b43158a114)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULUUULL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c684c622d6a62b18507031a114)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULUUUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 0 row2_UULUULLULUUULU row2_UULUULLULUUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULUUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row2_UULUULLULUUUU row2_UULUULLULUUUL

end HeunSpectralTrees.Finite.High.Generated
