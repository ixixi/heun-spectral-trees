module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUUUULU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨218750000,250000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac50c6286c57130862b1434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUUUULLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,218750000⟩,⟨687500000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e04c626c627132c60634270318136381318990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUUUULLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,218750000⟩,⟨625000000,687500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e26c632c7026313713990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUUUULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,218750000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULULUUUULLU row0_ULUUUULULUUUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUUUUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULULUUUULU row0_ULUUUULULUUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUUULUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨218750000,250000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c50c686c5713086b1434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUUULUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,218750000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4c2c627110c70271163031a1318884e6163130863138b818d098c4426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUUULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULULUUULUU row0_ULUUUULULUUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUUULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ad6c562b0c637971389b18c84c63634381a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUUUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULULUUULU row0_ULUUUULULUUULL

end HeunSpectralTrees.Finite.High.Generated
