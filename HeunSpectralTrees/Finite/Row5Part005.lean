module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULLLUU : Verified 5 ⟨⟨902343750,966796875⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18e0e07022e27416313c0b2e6398639b18c4c1738398c41b81898c0c604c90)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULLLUL : Verified 5 ⟨⟨902343750,966796875⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c612e17031c4090)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULLLU : Verified 5 ⟨⟨902343750,966796875⟩,⟨0,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row5_UULUUULLLUU row5_UULUUULLLUL

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULLLL : Verified 5 ⟨⟨902343750,966796875⟩,⟨0,125000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x18e12e1631318890c79635971388b89c44b189c45e04fa2582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULLL : Verified 5 ⟨⟨902343750,966796875⟩,⟨0,125000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row5_UULUUULLLU row5_UULUUULLLL

end HeunSpectralTrees.Finite.High.Generated
