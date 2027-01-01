module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUULUUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c0c604c622c62263110c606302631162b5318884e2717138863138b189c422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUULUULU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨218750000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c4e2c62710c6263116313884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUULUULL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨187500000,218750000⟩,⟨750000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0c604c622c462263110c60630263d162bd318884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUULUUL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULUUULUULU row4_UULUUULUUULUULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUULUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row4_UULUUULUUULUUU row4_UULUUULUUULUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUULULUU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨218750000,250000000⟩,⟨750000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1cc2e2710c62716313884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUULULUL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨187500000,218750000⟩,⟨750000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c54c622c60630263110c61630a63516b035a1318c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUULULU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULUUULULUU row4_UULUUULUUULULUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUULULLU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨218750000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1cc2e2710c627163138884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUULULLL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨187500000,218750000⟩,⟨750000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c54c622c60630263110c61630a6b15163035a1318d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUULULL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULUUULULLU row4_UULUUULUUULULLL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUULUL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row4_UULUUULUUULULU row4_UULUUULUUULULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUULU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row4_UULUUULUUULUU row4_UULUUULUUULUL

end HeunSpectralTrees.Finite.High.Generated
