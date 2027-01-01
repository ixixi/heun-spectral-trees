module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULULLUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ce6c630c6263182e7136318730398194e6073017b03d80a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULULLUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18d6c630c6263102d736318630398194e6073017303d80a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULULLU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULUUUULULLUU row2_UULUUULUUUULULLUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULULLLU : Verified 2 ⟨⟨1107421875,1125000000⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x188d42c46a14d6073017b03d80a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULULLLLU : Verified 2 ⟨⟨1089843750,1107421875⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ce6c630e7363182e263136318713189b18c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULULLLLL : Verified 2 ⟨⟨1089843750,1107421875⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18d6f0c6b7182c6b718639b8c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULULLLL : Verified 2 ⟨⟨1089843750,1107421875⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULUUUULULLLLU row2_UULUUULUUUULULLLLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULULLL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULUUUULULLLU row2_UULUUULUUUULULLLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULULL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULUUUULULLU row2_UULUUULUUUULULLL

end HeunSpectralTrees.Finite.High.Generated
