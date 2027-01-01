module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row5_UULUULUUUU : Verified 5 ⟨⟨966796875,1031250000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c4e22c6871363194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUULUUUL : Verified 5 ⟨⟨966796875,1031250000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c4c62a0e27506c627432d62a62b185071318816b153189c44398c40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUULUUU : Verified 5 ⟨⟨966796875,1031250000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row5_UULUULUUUU row5_UULUULUUUL

set_option maxHeartbeats 20000000 in
theorem row5_UULUULUUL : Verified 5 ⟨⟨902343750,966796875⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ac630c72c563506b1a8363438194c5631b80a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUULUU : Verified 5 ⟨⟨902343750,1031250000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row5_UULUULUUU row5_UULUULUUL

set_option maxHeartbeats 20000000 in
theorem row5_UULUULULUU : Verified 5 ⟨⟨966796875,1031250000⟩,⟨250000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ad4c622c56a63510d62a62b185063131a816c626310731881738831a0b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUULULUL : Verified 5 ⟨⟨966796875,1031250000⟩,⟨250000000,500000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c4e2c6a63110e263150638116e07027318816313188b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUULULU : Verified 5 ⟨⟨966796875,1031250000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row5_UULUULULUU row5_UULUULULUL

set_option maxHeartbeats 20000000 in
theorem row5_UULUULULL : Verified 5 ⟨⟨902343750,966796875⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ad610e87116d61631388862b1a831c0b4d6308630b630b9a438185a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUULUL : Verified 5 ⟨⟨902343750,1031250000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row5_UULUULULU row5_UULUULULL

set_option maxHeartbeats 20000000 in
theorem row5_UULUULU : Verified 5 ⟨⟨902343750,1031250000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row5_UULUULUU row5_UULUULUL

end HeunSpectralTrees.Finite.High.Generated
