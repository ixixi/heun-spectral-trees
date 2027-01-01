module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUULUUUUU : Verified 0 ⟨⟨1031250000,1050000000⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c710c7173c84c626318631b18c1631b18c318d8e60a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUULUUUUL : Verified 0 ⟨⟨1012500000,1031250000⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610c6163884e26310631318c1631b18c318d8c60a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUULUUUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULULUULLUULUUUUU row0_ULULUULLUULUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUULUUULU : Verified 0 ⟨⟨1031250000,1050000000⟩,⟨78125000,93750000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610c6163084e7073817131883898c40a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUULUUULL : Verified 0 ⟨⟨1012500000,1031250000⟩,⟨78125000,93750000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ae10c6163084c60630173839c0a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUULUUUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨78125000,93750000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULULUULLUULUUULU row0_ULULUULLUULUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUULUUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨78125000,93750000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUULLUULUUUU row0_ULULUULLUULUUUL

end HeunSpectralTrees.Finite.High.Generated
