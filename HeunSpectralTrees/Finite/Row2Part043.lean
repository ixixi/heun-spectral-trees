module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUULUUUU : Verified 2 ⟨⟨984375000,1125000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x18d4d62a0c7026d7107032c563087030b18d8426343158a13634358a131c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULUUUL : Verified 2 ⟨⟨984375000,1125000000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c4e26e072e0636314381a63813190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULUUU : Verified 2 ⟨⟨984375000,1125000000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row2_UULUULUUUU row2_UULUULUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULUULUUUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c0c2c62610d686171388318084)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULUULUUULU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ad0c56284e063022c6271163d318886b5389c414)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULUULUUULL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0c684c622e271631388862b1a814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULUULUUUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 0 row2_UULUULUULUUULU row2_UULUULUULUUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULUULUUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULUULUUUU row2_UULUULUULUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULUULUULU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18d0e02c70263110c76310634163131a8398e084)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULUULUULLU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ad0c56284c6063422c626311631318886b15389c414)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULUULUULLL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18d4c6a0e27102e2716313888730b5a814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULUULUULL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 0 row2_UULUULUULUULLU row2_UULUULUULUULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULUULUUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULUULUULU row2_UULUULUULUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULUULUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row2_UULUULUULUUU row2_UULUULUULUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULUULULU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨312500000,375000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ac50c686c6162b7130b1584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULUULULL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨250000000,312500000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c4c2c627110c7027117031a131c0884c571308631388b818d098c4426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULUULUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULUULULU row2_UULUULUULULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULUULU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row2_UULUULUULUU row2_UULUULUULUL

end HeunSpectralTrees.Finite.High.Generated
