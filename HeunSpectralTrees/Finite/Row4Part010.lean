module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLLU : Verified 4 ⟨⟨796875000,929687500⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c2d6b1c84e16370b5b5d8c4e502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLLL : Verified 4 ⟨⟨796875000,929687500⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 10) (bits := 0x1c6f970b1b8e9c2c84d7cb63cb85b1d09ee0703458c74f7c22c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLLL : Verified 4 ⟨⟨796875000,929687500⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row4_UUULLLLU row4_UUULLLLL

end HeunSpectralTrees.Finite.High.Generated
