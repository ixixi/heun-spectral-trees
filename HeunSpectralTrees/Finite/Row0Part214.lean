module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUULLLU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨312500000,375000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c56e279630b0e7063417030b70318131c08b189c0584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUULLLLU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨250000000,312500000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c684c63022c630263116c78631b18c263035e11634358c21318c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUULLLLL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨250000000,312500000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e02e0616c7026311631388b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUULLLL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨250000000,312500000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULUULLLLU row0_ULUUULUULLLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUULLL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULUULLLU row0_ULUUULUULLLL

end HeunSpectralTrees.Finite.High.Generated
