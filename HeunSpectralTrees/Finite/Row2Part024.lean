module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUULLUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨156250000,187500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c4e20c602c616308631414c710630b184270318116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUULLULU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4e22c6263010e7073816235084c62630863130b1818422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUULLULL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4c2c62610e70630163131084c62630863030b1818422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUULLUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULULUULLULU row2_UULUUULULUULLULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUULLU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULULUULLUU row2_UULUUULULUULLUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUULLLU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨156250000,187500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c0c2c63087014e06163184380a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUULLLLU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18ac614e070163831a0a0c62a6313818502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUULLLLL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18ae0610c63102c61634380862b818414)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUULLLL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULULUULLLLU row2_UULUUULULUULLLLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUULLL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULULUULLLU row2_UULUUULULUULLLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUULL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULULUULLU row2_UULUUULULUULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULULUUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ec2c63614c6361631b18ca0c6163030a2f61631b0a62b0b185e50630b818516)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULULUUL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ac50c56303084e063422e27162b1585070318516)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULULUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULULULUUU row2_UULUUULULULUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULULUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c0c684e0630a6e27132c6162b142631811630b1818531c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULULU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row2_UULUUULULULUU row2_UULUUULULULUL

end HeunSpectralTrees.Finite.High.Generated
