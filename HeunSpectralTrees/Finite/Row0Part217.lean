module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUUULUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨437500000,500000000⟩,⟨875000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c6c634c63631a2c63631a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUUULUUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨437500000,500000000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6e0634c637031a2e0636303181a7031b1818c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUUULUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨437500000,500000000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULULUUULUUUU row0_ULUUULULUUULUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUUULUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨437500000,500000000⟩,⟨750000000,875000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ef2c6363194c636319631b18ca0c6163bca7bcb18d8e506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUUULUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨437500000,500000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULULUUULUUU row0_ULUUULULUUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUUULULU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨437500000,500000000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634c63631a2c63631a631b18d10c7631a7b18d1631b18d31d8c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUUULULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨437500000,500000000⟩,⟨750000000,875000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2f794f79631b1ca0c61630a630bde506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUUULUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨437500000,500000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULULUUULULU row0_ULUUULULUUULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUUULU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨437500000,500000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULULUUULUU row0_ULUUULULUUULUL

end HeunSpectralTrees.Finite.High.Generated
