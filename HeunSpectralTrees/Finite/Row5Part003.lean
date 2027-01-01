module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULULUU : Verified 5 ⟨⟨902343750,966796875⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1d0c72f612e86342631b1a117b1e1381c0c90f61630b15b18c82)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULULUL : Verified 5 ⟨⟨902343750,966796875⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c6e32d6b2e070271b1811783a0bc1d0590c63796315388b81858a582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULULU : Verified 5 ⟨⟨902343750,966796875⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row5_UULUUULULUU row5_UULUUULULUL

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULULL : Verified 5 ⟨⟨902343750,966796875⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18ac5630b4a0d6318d02c563185318486b5416)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULUL : Verified 5 ⟨⟨902343750,966796875⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row5_UULUUULULU row5_UULUUULULL

end HeunSpectralTrees.Finite.High.Generated
