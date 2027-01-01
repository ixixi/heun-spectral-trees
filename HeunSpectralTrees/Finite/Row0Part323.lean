module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLULULUUU : Verified 0 ⟨⟨956250000,975000000⟩,⟨62500000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c6063016c61630863039c0b4e16308630b1842630b18439c5ce2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLULULUUL : Verified 0 ⟨⟨937500000,956250000⟩,⟨62500000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c6063016c616308630b18434d68630b1842630b18431858e2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLULULUU : Verified 0 ⟨⟨937500000,975000000⟩,⟨62500000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULULUULLULULUUU row0_ULULUULLULULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLULULULU : Verified 0 ⟨⟨937500000,975000000⟩,⟨62500000,93750000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c616303180a0c686b426b431858c2102)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLULULULL : Verified 0 ⟨⟨937500000,975000000⟩,⟨62500000,93750000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c684e063422c606b4263035a110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLULULUL : Verified 0 ⟨⟨937500000,975000000⟩,⟨62500000,93750000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULULUULLULULULU row0_ULULUULLULULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLULULU : Verified 0 ⟨⟨937500000,975000000⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUULLULULUU row0_ULULUULLULULUL

end HeunSpectralTrees.Finite.High.Generated
