module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUUUUULUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨109375000,117187500⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d684d686b18426d630870b1842630b18431858c2130)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUUUUULUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨109375000,117187500⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c684c686b426d686b426b14358c2130)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUUUUULU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨109375000,117187500⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLULUUUUUUULUU row1_ULUUUULLULUUUUUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUUUUULL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨109375000,117187500⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c57026e0630263431a130e070263031a13630318135a1ad0984)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUUUUUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨109375000,117187500⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLULUUUUUUULU row1_ULUUUULLULUUUUUUULL

end HeunSpectralTrees.Finite.High.Generated
