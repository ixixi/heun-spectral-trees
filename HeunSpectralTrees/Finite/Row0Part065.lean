module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUUUULUUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨203125000,218750000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ec74c7a2c63631a7bd10c63631a7b1d1631b81c0d318d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUUUULUULU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨187500000,203125000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c606c6863434c6370381a2d686b14263031a116b4358a131818d08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUUUULUULL : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨187500000,203125000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6e07034c63631a2c60630363431a1a631b81c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUUUULUUL : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨187500000,203125000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUUUUULUULU row0_ULUUUULUUUUUUULUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUUUULUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULUUUUUUULUUU row0_ULUUUULUUUUUUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUUUULULU : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨203125000,218750000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e22c7a63110f7a63117b18d31e884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUUUULULL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨187500000,203125000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ec634c7a2c63631a7b18d10c63631a63b18d17031b181c0d318d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUUUULUL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULUUUUUUULULU row0_ULUUUULUUUUUUULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUUUULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUUUUULUU row0_ULUUUULUUUUUUULUL

end HeunSpectralTrees.Finite.High.Generated
