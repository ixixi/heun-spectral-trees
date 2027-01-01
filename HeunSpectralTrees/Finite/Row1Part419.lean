module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUULULUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,187500000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e6c663132c63990c630363181a63181b18c0d1630b85318c058c602982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUULULULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c606c63032c63036318194c6363119631b18c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUULULULL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0d682c463194c7196385a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUULULUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,187500000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULLUUULULULU row1_ULUUULLUUULULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUULULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLUUULULUU row1_ULUUULLUUULULUL

end HeunSpectralTrees.Finite.High.Generated
