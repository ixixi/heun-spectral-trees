module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULUULLUU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ae20d686c607032c61630862b1436b4318194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULUULLUL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0c606e0632d628634363038194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULUULLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUULUULLUU row0_ULUUUULUULUULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULUULLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac56e06363194e0636396343181b18ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULUULL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨187500000,218750000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUULUULLU row0_ULUUUULUULUULLL

end HeunSpectralTrees.Finite.High.Generated
