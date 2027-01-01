module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULULUUUUU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d0c563084e06b422c62a7116d628630b984263b818d163185388b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULUUUUL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e22c56f027117130b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULUUUU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULULULUUUUU row0_ULULULUUUUL

end HeunSpectralTrees.Finite.High.Generated
