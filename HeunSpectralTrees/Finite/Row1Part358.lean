module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULULUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨93750000,109375000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e04c6063026c5630263031a132c60630263431a1363431a135a1ad0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULULUUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨93750000,109375000⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c626c6263132c62631363131818c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULULUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨93750000,109375000⟩,⟨812500000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLULUUULULUUU row1_ULUUUULLULUUULULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULULULU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨93750000,109375000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c630b4d686b422e063036303181a6b18431818d0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULULULL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨93750000,109375000⟩,⟨750000000,812500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c634c6063422c63631a6b4318ad10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULULUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨93750000,109375000⟩,⟨750000000,812500000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLULUUULULULU row1_ULUUUULLULUUULULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULULU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLULUUULULUU row1_ULUUUULLULUUULULUL

end HeunSpectralTrees.Finite.High.Generated
