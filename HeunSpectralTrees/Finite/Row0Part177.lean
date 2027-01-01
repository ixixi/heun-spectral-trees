module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLUULULUULU : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1cc622f10c62630318d171e886e6389971888631318d8c68bc6e34434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLUULULUULL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c2e14c620e170a718886e6311631063131818c08b8c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLUULULUUL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨109375000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULLUULULUULU row0_ULUUUULLUULULUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLUULULULUU : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨109375000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c2c0e1684e16870b8426e16380a71888631231818c098e40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLUULULULUL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨109375000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x188c44d6070b026c6a71070b8531a834)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLUULULULU : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨109375000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULLUULULULUU row0_ULUUUULLUULULULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLUULULULL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨109375000,125000000⟩,⟨500000000,625000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c6c634c62631134c636311a623581b581c2c0d26)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLUULULUL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨109375000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULLUULULULU row0_ULUUUULLUULULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLUULULL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨93750000,109375000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 1) (bits := 0x1)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLUULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨62500000,93750000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 1) (bits := 0x1)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated
