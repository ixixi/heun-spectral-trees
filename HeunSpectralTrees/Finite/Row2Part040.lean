module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULULUUU : Verified 2 ⟨⟨984375000,1019531250⟩,⟨109375000,125000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c614c617038ca0c6171bca6313189b18d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULULUUL : Verified 2 ⟨⟨984375000,1019531250⟩,⟨93750000,109375000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c614e07027038110c7026381163031a1b1898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULULUU : Verified 2 ⟨⟨984375000,1019531250⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULLULULUUU row2_UULUUULLULULUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULULULU : Verified 2 ⟨⟨984375000,1019531250⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c614c6163188b0c63630a6353189c4582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULULULL : Verified 2 ⟨⟨984375000,1019531250⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1ac614c61630a0d630a630b18502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULULUL : Verified 2 ⟨⟨984375000,1019531250⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row2_UULUUULLULULULU row2_UULUUULLULULULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULULU : Verified 2 ⟨⟨984375000,1019531250⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULLULULUU row2_UULUUULLULULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULULLUU : Verified 2 ⟨⟨984375000,1019531250⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c632c6873816c60631973831898c60b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULULLUL : Verified 2 ⟨⟨984375000,1019531250⟩,⟨78125000,93750000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18e14c6263116c626311631381c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULULLU : Verified 2 ⟨⟨984375000,1019531250⟩,⟨78125000,93750000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row2_UULUUULLULULLUU row2_UULUUULLULULLUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULULLL : Verified 2 ⟨⟨984375000,1019531250⟩,⟨62500000,78125000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c63116c6163180b4c616303188b630b818c05a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULULL : Verified 2 ⟨⟨984375000,1019531250⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULLULULLU row2_UULUUULLULULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULUL : Verified 2 ⟨⟨984375000,1019531250⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULLULULU row2_UULUUULLULULL

end HeunSpectralTrees.Finite.High.Generated
