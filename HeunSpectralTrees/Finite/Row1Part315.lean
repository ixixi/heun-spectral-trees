module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULULLLUU : Verified 1 ⟨⟨1102864583,1111979166⟩,⟨93750000,101562500⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4e263102c463026313dc6816c462263131e8163038da138dc698c6c6340b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULULLLUL : Verified 1 ⟨⟨1093750000,1102864583⟩,⟨93750000,101562500⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d684d70870b18426d6a6b850630b18531858c2834)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULULLLU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,101562500⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUUUUULULLLUU row1_ULUUUULLUUUUULULLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULULLLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,101562500⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c6063026d70631318834e71063139c0b71318835a98e21a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULULLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,101562500⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUUUUULULLLU row1_ULUUUULLUUUUULULLLL

end HeunSpectralTrees.Finite.High.Generated
