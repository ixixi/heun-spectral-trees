module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULUUUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c2c687014c68639731c318ca0c57030a63030b1a18506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULUUUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨218750000,250000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac50d6286c6162b63030b1584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULUUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨218750000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUULUUUUU row0_ULUUUULUULUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULUUUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨218750000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d4d62a0e063426c5630a6b153630b181853158a984)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULUUU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨218750000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUULUUUU row0_ULUUUULUULUUUL

end HeunSpectralTrees.Finite.High.Generated
