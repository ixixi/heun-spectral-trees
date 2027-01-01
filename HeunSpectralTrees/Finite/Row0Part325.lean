module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLUUUUUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨46875000,62500000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c6063016303180a6c626311630318131818c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLUUUUUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨31250000,46875000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c604f7871b8c22c62631318990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLUUUUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨31250000,62500000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULULUULLLUUUUUU row0_ULULUULLLUUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLUUUULU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨46875000,62500000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c63016c616303180b4c61703180b630b1818c05a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLUUUULL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨31250000,46875000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c602c6073014c630163180a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLUUUUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨31250000,62500000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULULUULLLUUUULU row0_ULULUULLLUUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLLUUUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUULLLUUUUU row0_ULULUULLLUUUUL

end HeunSpectralTrees.Finite.High.Generated
