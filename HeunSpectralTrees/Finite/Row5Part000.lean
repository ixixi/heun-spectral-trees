module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row5_UUUU : Verified 5 ⟨⟨773437500,1031250000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18f1284e26e22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UUULU : Verified 5 ⟨⟨773437500,1031250000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 10) (bits := 0x1d6974380a0e2b1502c728631843158ae1381c08863189858c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UUULLUUUU : Verified 5 ⟨⟨902343750,1031250000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4c622c61770397030a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UUULLUUULUU : Verified 5 ⟨⟨966796875,1031250000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c610c686c717318863432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UUULLUUULUL : Verified 5 ⟨⟨966796875,1031250000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ad4c6170a0e6b106d63630a7b1cb1850631358832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UUULLUUULU : Verified 5 ⟨⟨966796875,1031250000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row5_UUULLUUULUU row5_UUULLUUULUL

set_option maxHeartbeats 20000000 in
theorem row5_UUULLUUULL : Verified 5 ⟨⟨902343750,966796875⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ac620e86c627b85063432d6308703630b18438194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UUULLUUUL : Verified 5 ⟨⟨902343750,1031250000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row5_UUULLUUULU row5_UUULLUUULL

set_option maxHeartbeats 20000000 in
theorem row5_UUULLUUU : Verified 5 ⟨⟨902343750,1031250000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row5_UUULLUUUU row5_UUULLUUUL

set_option maxHeartbeats 20000000 in
theorem row5_UUULLUULU : Verified 5 ⟨⟨902343750,1031250000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2d710c616d76b1862b2e6310731817030b63318b198c4318590)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UUULLUULL : Verified 5 ⟨⟨902343750,1031250000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ac710c70630b2d696e71631318887138b63135a8358c21b98590)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UUULLUUL : Verified 5 ⟨⟨902343750,1031250000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row5_UUULLUULU row5_UUULLUULL

set_option maxHeartbeats 20000000 in
theorem row5_UUULLUU : Verified 5 ⟨⟨902343750,1031250000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row5_UUULLUUU row5_UUULLUUL

set_option maxHeartbeats 20000000 in
theorem row5_UUULLUL : Verified 5 ⟨⟨773437500,902343750⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 10) (bits := 0x1c4e22d6c63963431c20a7138b0d630a630b703c0b85b818d8e10c6506b9c432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UUULLU : Verified 5 ⟨⟨773437500,1031250000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row5_UUULLUU row5_UUULLUL

end HeunSpectralTrees.Finite.High.Generated
