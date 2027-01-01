module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUUUUU : Verified 4 ⟨⟨929687500,1062500000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1c0c70284)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUUUULUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x18c4d7104e22d686230a63110c62a63185063816e2635063032)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUUUULUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c50c570284c702616c7022)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUUUULU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row4_UULUUUUULUU row4_UULUUUUULUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUUUULL : Verified 4 ⟨⟨929687500,996093750⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x18e384c2e25631538862b985843631c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUUUUL : Verified 4 ⟨⟨929687500,1062500000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row4_UULUUUUULU row4_UULUUUUULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUUUU : Verified 4 ⟨⟨929687500,1062500000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUUUUU row4_UULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUUULU : Verified 4 ⟨⟨929687500,1062500000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18ac702610e063616381381b18884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUUULLUUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1ac54c562a0c6a713886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUUULLUULU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4e26284c7022e2628630b14271318110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUUULLUULL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ae20c573084e063022c627308730b984263435a110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUUULLUUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row4_UULUUUULLUULU row4_UULUUUULLUULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUUULLUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUUULLUUU row4_UULUUUULLUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUUULLUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x18ac62614e2616381388a0d728712b1898426c62863b1d8422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUUULLU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row4_UULUUUULLUU row4_UULUUUULLUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUUULLL : Verified 4 ⟨⟨929687500,996093750⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x18c50c5631b084c7022c62717031a1318887130b158c29c4437131a835c4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUUULL : Verified 4 ⟨⟨929687500,1062500000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row4_UULUUUULLU row4_UULUUUULLL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUUUL : Verified 4 ⟨⟨929687500,1062500000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUUULU row4_UULUUUULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUUU : Verified 4 ⟨⟨929687500,1062500000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row4_UULUUUUU row4_UULUUUUL

end HeunSpectralTrees.Finite.High.Generated
