module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULULUUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ac70c632c626310703190c636318703196b5b5ac31818c0c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULULUULU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ac54d630a0c6a6b502c626311631318886b1531898c6414)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULULUULL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18d4c6a0e263102e2716313888730b5a814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULULUUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 0 row2_UULUULULULUULU row2_UULUULULULUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULULUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULULULUUU row2_UULUULULULUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULULULU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ec630c632c636318630318194c636318630318196b5b5ac31a18c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULULULLU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ad4d6a0c6b6b502e7173886b5b58ac14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULULULLL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c4c6a0c6363182c6b6b58631b1ac14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULULULL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row2_UULUULULULULLU row2_UULUULULULULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULULUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULULULULU row2_UULUULULULULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULULU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row2_UULUULULULUU row2_UULUULULULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULULLU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c4c2c70263114c6271163031a1318c08a0c563b0863030b1898c6422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULULLLU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨312500000,375000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2e26390c63631970381b18c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULULLLL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨250000000,312500000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c0f2d7106b814c62631163131883898c40a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULULLL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULULULLLU row2_UULUULULULLLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULULL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row2_UULUULULULLU row2_UULUULULULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row2_UULUULULULU row2_UULUULULULL

end HeunSpectralTrees.Finite.High.Generated
