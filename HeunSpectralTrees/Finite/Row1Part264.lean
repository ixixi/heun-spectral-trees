module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULLULLUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨140625000,156250000⟩,⟨562500000,625000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6f2c63790c6379631b18c84e3787bc1631b18c38de0a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULLULLUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,140625000⟩,⟨562500000,625000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e06c632c7363190e0630363819713189b158c2c84f631970871b1acbe420)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULLULLU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨562500000,625000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULULUULLULLUU row1_ULUUUULULUULLULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULLULLL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨500000000,562500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ec2f790c6379631b18c84e96863cb8c20c5628630bd84263030bd818c0502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULLULL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULULUULLULLU row1_ULUUUULULUULLULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULLLU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨156250000,187500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1cac62714c70271634318a131c08a0e563130a638138b1a1ac5098c4506)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated
