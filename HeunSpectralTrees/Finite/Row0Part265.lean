module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULUUULUU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c63036318194c630363181963181b18c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULUUULUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c7032c63036318194c630363181963181b18c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULUUULU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLUULUUULUU row0_ULUUULLUULUUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULUUULLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨218750000,250000000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c616c6363194c6363196381b18ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULUUULLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c6363194c6363196381b1c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULUUULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLUULUUULLU row0_ULUUULLUULUUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULUUUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLUULUUULU row0_ULUUULLUULUUULL

end HeunSpectralTrees.Finite.High.Generated
