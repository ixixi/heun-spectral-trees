module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULLUUUU : Verified 5 ⟨⟨999023437,1031250000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18d4c6162310a6d46a262310b1188532)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULLUUUL : Verified 5 ⟨⟨966796875,999023437⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ac0d684c6963486b4b185c6426c61708630b8426b84b9c4358c25c6f2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULLUUU : Verified 5 ⟨⟨966796875,1031250000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row5_UULUUULLUUUU row5_UULUUULLUUUL

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULLUULU : Verified 5 ⟨⟨999023437,1031250000⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 10) (bits := 0x1c62b030a6e10c630a682c61713038980b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULLUULL : Verified 5 ⟨⟨966796875,999023437⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 10) (bits := 0x1ad2e2b818a1853718c2990c46b02630b184358c21ac610532)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULLUUL : Verified 5 ⟨⟨966796875,1031250000⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row5_UULUUULLUULU row5_UULUUULLUULL

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULLUU : Verified 5 ⟨⟨966796875,1031250000⟩,⟨0,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row5_UULUUULLUUU row5_UULUUULLUUL

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULLULUU : Verified 5 ⟨⟨966796875,1031250000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2c610c60630b2c6163086b184b9c414c61630a630b431188510)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULLULUL : Verified 5 ⟨⟨966796875,1031250000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ac0c632d60630b8414c626b0358110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULLULU : Verified 5 ⟨⟨966796875,1031250000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row5_UULUUULLULUU row5_UULUUULLULUL

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULLULL : Verified 5 ⟨⟨966796875,1031250000⟩,⟨0,62500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ad0e17084c696308623185c21a2c463116b0385a110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULLUL : Verified 5 ⟨⟨966796875,1031250000⟩,⟨0,125000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row5_UULUUULLULU row5_UULUUULLULL

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULLU : Verified 5 ⟨⟨966796875,1031250000⟩,⟨0,125000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row5_UULUUULLUU row5_UULUUULLUL

end HeunSpectralTrees.Finite.High.Generated
