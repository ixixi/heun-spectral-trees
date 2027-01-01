module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UUUU : Verified 4 ⟨⟨796875000,1062500000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x1e0ac5703a13084f426f022)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULUUU : Verified 4 ⟨⟨796875000,1062500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18e50e62b106318162b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULUULU : Verified 4 ⟨⟨929687500,1062500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1cc2ec62638162b0e061636b8380b1584c616330b8630b185c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULUULL : Verified 4 ⟨⟨796875000,929687500⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c4c2c562ba7110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULUUL : Verified 4 ⟨⟨796875000,1062500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row4_UUULUULU row4_UUULUULL

set_option maxHeartbeats 20000000 in
theorem row4_UUULUU : Verified 4 ⟨⟨796875000,1062500000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row4_UUULUUU row4_UUULUUL

set_option maxHeartbeats 20000000 in
theorem row4_UUULULU : Verified 4 ⟨⟨796875000,1062500000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 12) (bits := 0x18ad696bcb1a5359b9c45d2d8c2c6129ac862b5898dac4426b130)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULULL : Verified 4 ⟨⟨796875000,1062500000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 10) (bits := 0x1ea0d696b1a535b58dc2c69c862bb15a5c0c29cc358c2c61418ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULUL : Verified 4 ⟨⟨796875000,1062500000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row4_UUULULU row4_UUULULL

set_option maxHeartbeats 20000000 in
theorem row4_UUULU : Verified 4 ⟨⟨796875000,1062500000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row4_UUULUU row4_UUULUL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUUUUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x18cc62c6162630b110e07016c6716331884c663163b131d8886b1436b18431a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUUUUL : Verified 4 ⟨⟨929687500,996093750⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2e710c56d68634c6173886363431a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUUUU : Verified 4 ⟨⟨929687500,1062500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 0 row4_UUULLUUUUU row4_UUULLUUUUL

end HeunSpectralTrees.Finite.High.Generated
