module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLULUUU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨117187500,125000000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d0d684d686b18426c56308630b9842630b98431858c4e2130)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLULUUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨117187500,125000000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c606c6063434d686b1426b14358c2130)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLULUU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨117187500,125000000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUUUUULLULUUU row1_ULUUUULLUUUUULLULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLULUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨117187500,125000000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c7034e0634363031a1a0e0630263031a1363435a1358a1ac610984)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLULU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨117187500,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUUUUULLULUU row1_ULUUUULLUUUUULLULUL

end HeunSpectralTrees.Finite.High.Generated
