module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUULULUUU : Verified 0 ⟨⟨993750000,1012500000⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610c6163084e7171388863138cb18d8c6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUULULUUL : Verified 0 ⟨⟨993750000,1012500000⟩,⟨62500000,78125000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2c610c6163084c68738173883898c40a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUULULUU : Verified 0 ⟨⟨993750000,1012500000⟩,⟨62500000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULULUULLUULULUUU row0_ULULUULLUULULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUULULULU : Verified 0 ⟨⟨975000000,993750000⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610c6163084c6173887138cb89c6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUULULULL : Verified 0 ⟨⟨975000000,993750000⟩,⟨62500000,78125000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2e10c6163084c60630173839c40a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUULULUL : Verified 0 ⟨⟨975000000,993750000⟩,⟨62500000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULULUULLUULULULU row0_ULULUULLUULULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUULULU : Verified 0 ⟨⟨975000000,1012500000⟩,⟨62500000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULULUULLUULULUU row0_ULULUULLUULULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUULULLU : Verified 0 ⟨⟨975000000,1012500000⟩,⟨62500000,93750000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c6063014d68630b18422c6063016303180a6303180b1858d2110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUULULLL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨62500000,93750000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d684c686b422d686b426b43858c2110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUULULL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨62500000,93750000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULULUULLUULULLU row0_ULULUULLUULULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUULUL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUULLUULULU row0_ULULUULLUULULL

end HeunSpectralTrees.Finite.High.Generated
