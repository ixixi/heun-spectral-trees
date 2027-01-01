module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUULUULLUU : Verified 2 ⟨⟨984375000,1054687500⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ac6c6162b0c6162b634380b818584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULUULLUL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c0c2c687014d6286341630b984358a0a0c6342711634314b15cc218d0506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULUULLU : Verified 2 ⟨⟨984375000,1054687500⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULUULLUU row2_UULUULUULLUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULUULLL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18ac56b0c77970315b18c84c6363b58c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULUULL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row2_UULUULUULLU row2_UULUULUULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULUUUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18ef2c636390c636397031b18c84c6363b0a63b0b1d8e502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULUUULU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨437500000,500000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c56e0701630b4e061630b6303180b185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULUUULL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨375000000,437500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c6c632c60703703194c60703703196303181b181c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULUUUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULULUUULU row2_UULUULULUUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULUUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row2_UULUULULUUUU row2_UULUULULUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULUUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c6d630c616b631b18c84c763186b1b185ac22c628630b1d842634358e116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row2_UULUULULUUU row2_UULUULULUUL

end HeunSpectralTrees.Finite.High.Generated
