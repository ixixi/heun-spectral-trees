module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULLLLUU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18d0e02d630863414c6273887131881730b1858c2c3185ee20a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULLLLULU : Verified 2 ⟨⟨1072265625,1089843750⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18e2e363190c61631b8882f79631b18c87b8b18d8c6414)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULLLLULL : Verified 2 ⟨⟨1054687500,1072265625⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1ac610c6163084c6286b18422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULLLLUL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULUUUULLLLULU row2_UULUUULUUUULLLLULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULLLLU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULUUUULLLLUU row2_UULUUULUUUULLLLUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULLLLLU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c0e02c62863414e263106b1881630b58ac318dcc20a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULLLLLL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c50d63084c686b18422c61738863139c41630bde431adae160a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULLLLL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULUUUULLLLLU row2_UULUUULUUUULLLLLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULLLL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULUUUULLLLU row2_UULUUULUUUULLLLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUULUU : Verified 2 ⟨⟨984375000,1054687500⟩,⟨218750000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ac614c62a6e0616388380a7131c131c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUULULU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨187500000,218750000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1cc620c6262b18504c707131a822d710631358a82638398c4116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUULULL : Verified 2 ⟨⟨984375000,1019531250⟩,⟨187500000,218750000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1c0c2c707014e06342638116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUULUL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨187500000,218750000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULUUULULU row2_UULUUULUUULULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUULU : Verified 2 ⟨⟨984375000,1054687500⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULUUULUU row2_UULUUULUUULUL

end HeunSpectralTrees.Finite.High.Generated
