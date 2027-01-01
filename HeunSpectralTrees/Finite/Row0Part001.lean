module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULUUUU : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ac50c6163084c63022c456c5628730b9842703181172b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUUULUU : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c4c6c622c626363110c606c626362b1d063131881630b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUUULULUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c54c562a0e7102)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUUULULUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2c56c6061630b4c606162b63431b1818ca0c57630b1a62b1b1858d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUUULULU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row0_UUULUUULULUU row0_UUULUUULULUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUUULULL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x18c2c6c636394c61637031b1ca0c7630b1a63b1858d02c6a6315063816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUUULUL : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_UUULUUULULU row0_UUULUUULULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUUULU : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_UUULUUULUU row0_UUULUUULUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUUULLU : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c4c2e2610c6e26310738817030)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUUULLL : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x18c614d631a0c62631502c70616c563862b1b1858c2631d3158e816381380b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUUULL : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_UUULUUULLU row0_UUULUUULLL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUUUL : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_UUULUUULU row0_UUULUUULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUUU : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_UUULUUUU row0_UUULUUUL

end HeunSpectralTrees.Finite.High.Generated
