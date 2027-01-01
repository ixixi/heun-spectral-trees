module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUULUUU : Verified 2 ⟨⟨984375000,1125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1c0c6e072e707036343190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUULUULU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c6c614d636303180a0c63630b1a6b1b1858d02c6a6315063131a816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUULUULL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c604c63a2c7631a63b18d10e2631071318816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUULUUL : Verified 2 ⟨⟨984375000,1125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row2_UUULLUULUULU row2_UUULLUULUULL

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUULUU : Verified 2 ⟨⟨984375000,1125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row2_UUULLUULUUU row2_UUULLUULUUL

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUULULUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18ac74c76b1a0e26363b1d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUULULULU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨562500000,625000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c614c62a6c616303180a6b18530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUULULULL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨500000000,562500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2d6c61630b4c61630b6303180b185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUULULUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row2_UUULLUULULULU row2_UUULLUULULULL

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUULULU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row2_UUULLUULULUU row2_UUULLUULULUL

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUULULL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c614e26c61630a63530c630a713630b185318982c62631507139c16)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUULUL : Verified 2 ⟨⟨984375000,1125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row2_UUULLUULULU row2_UUULLUULULL

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUULU : Verified 2 ⟨⟨984375000,1125000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row2_UUULLUULUU row2_UUULLUULUL

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUULLU : Verified 2 ⟨⟨984375000,1125000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18e20c702e06314270318110c6163631380b18582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUULLLU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ec70d63630b184e06318426318132e063016b1c3d8e0a638139c40b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUULLLL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ac6d632c63a713590e7171388870380b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUULLL : Verified 2 ⟨⟨984375000,1125000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row2_UUULLUULLLU row2_UUULLUULLLL

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUULL : Verified 2 ⟨⟨984375000,1125000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row2_UUULLUULLU row2_UUULLUULLL

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUUL : Verified 2 ⟨⟨984375000,1125000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row2_UUULLUULU row2_UUULLUULL

end HeunSpectralTrees.Finite.High.Generated
