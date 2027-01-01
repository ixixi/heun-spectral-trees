module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULULUUU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d6d630b4c630b6b185a0c61630b631b18ca630b185b18d8c6506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULULUUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c607194c7963038ca0c636319631b18ca631b18cb18d8c6506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULULUU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLLULULUUU row0_ULUUULLLULULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULULULU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e3794c61631b8ca0c63635a631b58ad02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULULULL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c614c61630a0e3631a631b18d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULULUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULLLULULULU row0_ULUUULLLULULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLULULU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLLULULUU row0_ULUUULLLULULUL

end HeunSpectralTrees.Finite.High.Generated
