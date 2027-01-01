module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLUUULUU : Verified 0 ⟨⟨975000000,1012500000⟩,⟨46875000,62500000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c6063016c616303180b4c616303180b630b1818d05a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLUUULUL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨31250000,46875000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0e27102c6071b8c14c60630271bc38dc6110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLUUULU : Verified 0 ⟨⟨975000000,1012500000⟩,⟨31250000,62500000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULULUULLLUUULUU row0_ULULUULLLUUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLUUULLU : Verified 0 ⟨⟨975000000,1012500000⟩,⟨46875000,62500000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e0c632c61703180b4c616380b630b1818c05a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLUUULLL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨31250000,46875000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c602c6063014c630163031c0a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLUUULL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨31250000,62500000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULULUULLLUUULLU row0_ULULUULLLUUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLUUUL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUULLLUUULU row0_ULULUULLLUUULL

end HeunSpectralTrees.Finite.High.Generated
