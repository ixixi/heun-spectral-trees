module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUUUULUU : Verified 1 ⟨⟨947916666,984374999⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac610c6173884c6371b18c22c617b887bcb58c2c263031a1b5a1ad0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUUUULUL : Verified 1 ⟨⟨947916666,984374999⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c684c631a2d6862b1842631b1c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUUUULU : Verified 1 ⟨⟨947916666,984374999⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUULULLUUUULUU row1_ULUULULLUUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUUUULLU : Verified 1 ⟨⟨947916666,984374999⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c6163184c636381a2e0630363035a1a6381b1818d0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUUUULLL : Verified 1 ⟨⟨947916666,984374999⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c604c71a2c686b184271b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUUUULL : Verified 1 ⟨⟨947916666,984374999⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUULULLUUUULLU row1_ULUULULLUUUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUUUUL : Verified 1 ⟨⟨947916666,984374999⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUULULLUUUULU row1_ULUULULLUUUULL

end HeunSpectralTrees.Finite.High.Generated
