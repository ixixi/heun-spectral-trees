module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULUULUUUUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨93750000,125000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ad610c63707016c6271163886b5343898c0b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULUULUUUUL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨62500000,93750000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2c614c6263132e63190d630b631318997318c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULUULUUUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULLUULUULUUUUU row4_UULLUULUULUUUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULUULUUUL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c732c710c6263197084d62862b1843730b8431898c658e21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULUULUUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row4_UULLUULUULUUUU row4_UULLUULUULUUUL

end HeunSpectralTrees.Finite.High.Generated
