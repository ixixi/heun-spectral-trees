module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULUULUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,187500000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1cc0e604c60c6303631a63181b18c0d171b18c0cb8d8c606502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULUULUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,187500000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c622e214c620d7063181963181b8dc60a639b18c0cb1cd8c606502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULUULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLUULUULUU row0_ULUUULLUULUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULUULLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,187500000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c44c6063022c630163180a0d686b816b439c60a6b438dc60b18dc6e30502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULUULLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,187500000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c602c6063014c634163180a0c6863196b4318ca6b4318cb5a18e06502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULUULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLUULUULLU row0_ULUUULLUULUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULUUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLUULUULU row0_ULUUULLUULUULL

end HeunSpectralTrees.Finite.High.Generated
