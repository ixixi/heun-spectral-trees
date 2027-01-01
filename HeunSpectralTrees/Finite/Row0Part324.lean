module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLULULLUU : Verified 0 ⟨⟨918750000,937500000⟩,⟨62500000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c6163086e16308630b18434d68630b184262b18431858c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLULULLUL : Verified 0 ⟨⟨900000000,918750000⟩,⟨62500000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d686d68630b18434c686b426b431858c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLULULLU : Verified 0 ⟨⟨900000000,937500000⟩,⟨62500000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULULUULLULULLUU row0_ULULUULLULULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLULULLL : Verified 0 ⟨⟨900000000,937500000⟩,⟨62500000,93750000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c616c6063434c63703181a2c630b63035a1a63181b181ad0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLULULL : Verified 0 ⟨⟨900000000,937500000⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUULLULULLU row0_ULULUULLULULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLULLUU : Verified 0 ⟨⟨937500000,975000000⟩,⟨93750000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c604c63426d630a6b18506b185315c0c2834)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLULLUL : Verified 0 ⟨⟨937500000,975000000⟩,⟨62500000,93750000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac610c617bc84e3635a71b18d1631b18c2d318d8c606884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLULLU : Verified 0 ⟨⟨937500000,975000000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULULUULLULLUU row0_ULULUULLULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLULLL : Verified 0 ⟨⟨900000000,937500000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0d63084c71a638d17b18d3d8c6884c60631363531a83985c4e21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLULL : Verified 0 ⟨⟨900000000,975000000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULULUULLULLU row0_ULULUULLULLL

end HeunSpectralTrees.Finite.High.Generated
