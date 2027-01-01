module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUULLUU : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c622d70630318116c6073817318831898c40b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUULLUL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c626c62630318132c62703117038131818c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUULLU : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row3_UULUUULLUUULLUU row3_UULUUULLUUULLUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUULLL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0c63132c636318194e63107035c197138c31ae0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUULL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row3_UULUUULLUUULLU row3_UULUUULLUUULLL

end HeunSpectralTrees.Finite.High.Generated
