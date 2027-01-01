module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUUUU : Verified 2 ⟨⟨984375000,1125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2c6c61634e06163630380b15a0c6076343a630b1b1858d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUUULUUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c0d684c626c606b4263132c60636b431a6b435a1318990e637319631398c86)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUUULUUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c6c60634c6363031a2c6163630b1a63031b1818d10c626310631318816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUUULUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row2_UUULLUUULUUU row2_UUULLUUULUUL

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUUULULU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ac614c70a6d6b631b818ca0e271163139c86)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUUULULL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c790c763963b1c84e7107138816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUUULUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row2_UUULLUUULULU row2_UUULLUUULULL

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUUULU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row2_UUULLUUULUU row2_UUULLUUULUL

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUUULLUU : Verified 2 ⟨⟨984375000,1054687500⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18e04c63422e263116c6302631363035a1318990e263963139c86)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUUULLUL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ec74c627132c77031a63b1818d10e2711631318886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUUULLU : Verified 2 ⟨⟨984375000,1054687500⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row2_UUULLUUULLUU row2_UUULLUUULLUL

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUUULLL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ac614e163ca0c6163886c6a630b6318531a98630b98e432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUUULL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row2_UUULLUUULLU row2_UUULLUUULLL

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUUUL : Verified 2 ⟨⟨984375000,1125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row2_UUULLUUULU row2_UUULLUUULL

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUUU : Verified 2 ⟨⟨984375000,1125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row2_UUULLUUUU row2_UUULLUUUL

end HeunSpectralTrees.Finite.High.Generated
