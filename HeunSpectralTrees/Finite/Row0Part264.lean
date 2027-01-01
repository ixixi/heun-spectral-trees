module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULUUUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c606e063032e06303630318194c60634363031a1963031a1b181ad0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULUUUUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c606c63032c63036318194c63037031a1963181b18d0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULUUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLUULUUUUUU row0_ULUUULLUULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULUUUULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨218750000,250000000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e06c7032c63036318194e06303703181963031a1b1818c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULUUUULL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c606c63032c63036318194c6303703181963181b818c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULUUUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLUULUUUULU row0_ULUUULLUULUUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLUULUUUUU row0_ULUUULLUULUUUUL

end HeunSpectralTrees.Finite.High.Generated
