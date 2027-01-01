module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULLUUULLUU : Verified 0 ⟨⟨750000000,825000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c616e3631971388b0f6163b1c86)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUUULLUL : Verified 0 ⟨⟨750000000,825000000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632e27137138990c626396b18d3898c86)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUUULLU : Verified 0 ⟨⟨750000000,825000000⟩,⟨250000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULLUUULLUU row0_ULLUUULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUUULLL : Verified 0 ⟨⟨750000000,825000000⟩,⟨250000000,500000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2f790c57b086c6370b586b18432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUUULL : Verified 0 ⟨⟨750000000,825000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULLUUULLU row0_ULLUUULLL

end HeunSpectralTrees.Finite.High.Generated
