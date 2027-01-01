module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLULLLU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,140625000⟩,⟨750000000,812500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ae16d630b4c616303185a2d60630b6b031885a6303180b1858c2d16)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLULLLL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨125000000,140625000⟩,⟨750000000,812500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d63084c686b422c56308630b98426b18431858c2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLULLL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,140625000⟩,⟨750000000,812500000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULLULLULLLU row1_ULUUUULUUULLULLULLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLLUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622e63110c63631a6303581163131c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLLUUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨750000000,812500000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622e63110c6302631851631318886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLLUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULLULLLUUU row1_ULUUUULUUULLULLLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLLUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc622e0e6bd17886c631163106313de8bc434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLLU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUULLULLLUU row1_ULUUUULUUULLULLLUL

end HeunSpectralTrees.Finite.High.Generated
