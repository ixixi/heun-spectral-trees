module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUUUUULUU : Verified 1 ⟨⟨1002604166,1020833333⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c6163086d6308630b18434d6862b18436b18431858c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUUUUULUL : Verified 1 ⟨⟨984374999,1002604166⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d686d686b18434c6063436b4358c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUUUUULU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULULLUUUUULUU row1_ULUULULLUUUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUUUUULL : Verified 1 ⟨⟨984374999,1020833333⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e06c6063434c63703181a2c60634363435a1a7031a1b1a1ad0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUUUUUL : Verified 1 ⟨⟨984374999,1020833333⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUULULLUUUUULU row1_ULUULULLUUUUULL

end HeunSpectralTrees.Finite.High.Generated
