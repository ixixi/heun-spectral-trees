module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULULLLUUUUU : Verified 2 ⟨⟨914062500,984375000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ec684c63a2d6318631b5ac2631b81c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULULLLUUUUL : Verified 2 ⟨⟨914062500,984375000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18d0d63084e06b1422c617388738b18d8c6427035a131a1ac50990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULULLLUUUU : Verified 2 ⟨⟨914062500,984375000⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row2_UULULLLUUUUU row2_UULULLLUUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULULLLUUULU : Verified 2 ⟨⟨914062500,984375000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ec2c6363194c6170380a638131c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULULLLUUULL : Verified 2 ⟨⟨914062500,984375000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4e22c70263116c702638117031a13818d08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULULLLUUUL : Verified 2 ⟨⟨914062500,984375000⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row2_UULULLLUUULU row2_UULULLLUUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULULLLUUU : Verified 2 ⟨⟨914062500,984375000⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row2_UULULLLUUUU row2_UULULLLUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULULLLUULUU : Verified 2 ⟨⟨949218750,984375000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ad0d7084c616308630b1c4426d630870b1842630b9c431c58c4c622132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULULLLUULUL : Verified 2 ⟨⟨914062500,949218750⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c4e20c6a6b18506e06342634358c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULULLLUULU : Verified 2 ⟨⟨914062500,984375000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 0 row2_UULULLLUULUU row2_UULULLLUULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULULLLUULL : Verified 2 ⟨⟨914062500,984375000⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1cc0c70a70b8502c6070b84385c2110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULULLLUUL : Verified 2 ⟨⟨914062500,984375000⟩,⟨0,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row2_UULULLLUULU row2_UULULLLUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULULLLUU : Verified 2 ⟨⟨914062500,984375000⟩,⟨0,250000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row2_UULULLLUUU row2_UULULLLUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULULLLULU : Verified 2 ⟨⟨914062500,984375000⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x18c614c61634380a0e2a6bde502e27116358a1318d0887535ec2816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULULLLULL : Verified 2 ⟨⟨914062500,984375000⟩,⟨0,125000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x18e22c627035c2110c71a703a9978131ae109b1d09ad63084c82)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULULLLUL : Verified 2 ⟨⟨914062500,984375000⟩,⟨0,250000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row2_UULULLLULU row2_UULULLLULL

set_option maxHeartbeats 20000000 in
theorem row2_UULULLLU : Verified 2 ⟨⟨914062500,984375000⟩,⟨0,250000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 2 row2_UULULLLUU row2_UULULLLUL

end HeunSpectralTrees.Finite.High.Generated
