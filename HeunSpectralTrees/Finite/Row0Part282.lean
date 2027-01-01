module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUULLLUU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac616c61630b0c617030b7030b181c0584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUULLLUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c63036318194c63036381963035a1b1818d0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUULLLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLLUULLLUU row0_ULUUULLLUULLLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUULLLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2f790e379631b18c84f6318635b58ac22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUULLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLLUULLLU row0_ULUUULLLUULLLL

end HeunSpectralTrees.Finite.High.Generated
