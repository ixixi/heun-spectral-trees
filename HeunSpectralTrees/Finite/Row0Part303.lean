module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULLLL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨0,62500000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x1f9b898c734d1288)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULLU : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1d63584e381a2c6b584263b18e816c571d50616)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULLLU : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨0,250000000⟩,⟨125000000,250000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1888e075a1363e5a02e3797038cbc09d058631bcbd8d0c68698ac6432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULLLL : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨0,250000000⟩,⟨0,125000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 5) (bits := 0x18e0630b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULLL : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨0,250000000⟩,⟨0,250000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUULLLU row0_ULUULLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUULL : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨0,500000000⟩,⟨0,250000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULUULLU row0_ULUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUUUU : Verified 0 ⟨⟨900000000,1050000000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c50e2616313084e3026c70617131b898c31c40a6381530)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated
