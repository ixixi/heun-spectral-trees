module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULLLLU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x188c637102c4631b8c14c6b46313189b8e641639a31898c4dc7320a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULLLLLU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c626c6263132c6313631318990c63136313189963189b1898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULLLLLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4c632c6263190c626319631318c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULLLLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUUUULLLLLU row1_ULUUUULLUUUULLLLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULLLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUUUULLLLU row1_ULUUUULLUUUULLLLL

end HeunSpectralTrees.Finite.High.Generated
