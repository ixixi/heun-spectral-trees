module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUUULU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ac63026394e261630358e13818ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUUULL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c2c6363d063194c631a63196bc3d8c6131898c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUUUL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULULUULUUULU row0_ULULUULUUULL

end HeunSpectralTrees.Finite.High.Generated
