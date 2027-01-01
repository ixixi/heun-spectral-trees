module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLLLLUU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,101562500⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c684d686b426c61630a63180b118c0530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLLLLUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,101562500⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c686c606b434c616380b630b1c05a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLLLLU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,101562500⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUUUUULLLLLUU row1_ULUUUULLUUUUULLLLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLLLLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,101562500⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c7026c62630318130c62703181363131818c2984)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLLLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,101562500⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUUUUULLLLLU row1_ULUUUULLUUUUULLLLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 1) (bits := 0x1)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated
