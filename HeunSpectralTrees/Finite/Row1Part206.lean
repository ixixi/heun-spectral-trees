module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLUUUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c616d606b434c606216303180a2c63631a635b5c2d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLUUUUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨625000000,687500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c616e1630b4d6862b422e371a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLUUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUULLULLUUUUU row1_ULUUUULUUULLULLUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLUUUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨750000000,812500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2d684c606b022e371a6318110c6162310a630b1851631b18d31858c2886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULLUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULLULLUUUU row1_ULUUUULUUULLULLUUUL

end HeunSpectralTrees.Finite.High.Generated
