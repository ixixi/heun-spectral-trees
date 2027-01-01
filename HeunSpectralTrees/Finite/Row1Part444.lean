module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLULUUUUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x188c4d686bc22e170870b842638b9c4431c58e16116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLULUUUUUL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c604d686b422c6170870b842630b18431858c2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLULUUUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLLULUUUUUU row1_ULUUULLLULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLULUUUULU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c604d686b422c616308630b842630b1843185ce2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLULUUUULL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c604c6063422d70870b18426b18431858c2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLULUUUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLLULUUUULU row1_ULUUULLLULUUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLULUUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLLULUUUUU row1_ULUUULLLULUUUUL

end HeunSpectralTrees.Finite.High.Generated
