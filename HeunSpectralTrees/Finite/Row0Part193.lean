module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULLLLU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨62500000,78125000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4e3702c6271b814c62473189b188163123898c4def40a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULLLLLU : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨62500000,78125000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c70a0c70a7318982c63136b189873189b898c4c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULLLLLL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨62500000,78125000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ce0e263102c62631071b8c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULLLLL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨62500000,78125000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULLULULLLLLU row0_ULUUUULLULULLLLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULLLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨62500000,78125000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULLULULLLLU row0_ULUUUULLULULLLLL

end HeunSpectralTrees.Finite.High.Generated
