module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULLLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c622c70263116c606b184263035e1163431858c213181ec6308b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULLLLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d6d630b4d630b6b185a0c6a6318506b18431858c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULLLLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ae30c6363584c63703181a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULLLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLLULLLLU row0_ULUUULLLULLLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLLULLLU row0_ULUUULLLULLLL

end HeunSpectralTrees.Finite.High.Generated
