module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULUUUUU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1cc630d637138984c77031a2d7106b8836353189b58d8ef2827031b1c18c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULUUUULU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4c6a0c702d62a62b185071318814e26310635358a827039c4116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULUUUULL : Verified 1 ⟨⟨947916666,984374999⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6d6b0c632e271363131898634318194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULUUUUL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULULUUUULU row1_ULUULULUUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULUUUU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUULULUUUUU row1_ULUULULUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULUUUL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ac63794c76163b18d318ca0c63aa62b18e9e506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULUUU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨187500000,250000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUULULUUUU row1_ULUULULUUUL

end HeunSpectralTrees.Finite.High.Generated
