module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLLLUUU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨101562500,109375000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d684d630870b18426e1630870b1842630b1843185cf2130)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLLLUUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨101562500,109375000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d686d686b8434d7086b84270b18431858c2130)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLLLUU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨101562500,109375000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUUUUULLLLUUU row1_ULUUUULLUUUUULLLLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLLLUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨101562500,109375000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e04c6063026c60630263431a130e070263031813630318135a1ad0984)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLLLU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨101562500,109375000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUUUUULLLLUU row1_ULUUUULLUUUUULLLLUL

end HeunSpectralTrees.Finite.High.Generated
