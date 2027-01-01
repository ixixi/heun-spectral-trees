module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULUULUUUU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d4d62a0c6a6b1506c63631a7b18d170381b1a18c0d318d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULUULUUUL : Verified 1 ⟨⟨947916666,984374999⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4d630a0c7a63117b18d31e884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULUULUUU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULULUULUUUU row1_ULUULULUULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULUULUULU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c56b4c6379631b18ca0c63639631b18ca7030b181c053818d098e04584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULUULUULL : Verified 1 ⟨⟨947916666,984374999⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac634c63631a0c636b5a6b5b18d8e504)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULUULUUL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULULUULUULU row1_ULUULULUULUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULUULUU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUULULUULUUU row1_ULUULULUULUUL

end HeunSpectralTrees.Finite.High.Generated
