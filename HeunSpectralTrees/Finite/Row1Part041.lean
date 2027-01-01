module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUUULLULUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨164062500,171875000⟩,⟨875000000,937500000⟩,⟨812500000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c6f0f702c636318631b8c14e686b01631bc3dc0a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUUULLULUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,164062500⟩,⟨875000000,937500000⟩,⟨812500000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c6c630c6363182e7136398635b18c14c6371871b816303181b18d8c60a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUUULLULU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨812500000,875000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUUULUUULLULUU row1_ULUUUULUUUULUUULLULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUUULLULLU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨164062500,171875000⟩,⟨875000000,937500000⟩,⟨750000000,812500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ee0e682c6371871bc14d6063017b839a0a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUUULLULLL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,164062500⟩,⟨875000000,937500000⟩,⟨750000000,812500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c6c630c63782c6b6318631b18c14f707341623181b8de0a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUUULLULL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨750000000,812500000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUUULUUULLULLU row1_ULUUUULUUUULUUULLULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUUULLUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULUUULLULU row1_ULUUUULUUUULUUULLULL

end HeunSpectralTrees.Finite.High.Generated
