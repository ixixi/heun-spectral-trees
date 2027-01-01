module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULULUULULUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c56c61630b0e71738b71388b89c584f7163bc8731b18cb9cdcc6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULUULULULU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨250000000,312500000⟩,⟨875000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ae34e732f71a738990d631a7b18d063d3d8c6816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULUULULULL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨250000000,312500000⟩,⟨750000000,875000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c4c632c6263110e26310631b8816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULUULULUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULULULUULULULU row0_ULULULUULULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULUULULU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row0_ULULULUULULUU row0_ULULULUULULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULUULULLU : Verified 0 ⟨⟨975000000,1012500000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad6d6b0c61630b630b18584c617388631b1cb18d8c6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULUULULLL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2e3790e7106bc16c62631963d31ac863531e831898f40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULUULULL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row0_ULULULUULULLU row0_ULULULUULULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULUULUL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row0_ULULULUULULU row0_ULULULUULULL

end HeunSpectralTrees.Finite.High.Generated
