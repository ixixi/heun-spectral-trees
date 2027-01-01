module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULUUULLLU : Verified 1 ⟨⟨1139322916,1143880208⟩,⟨125000000,128906250⟩,⟨984375000,1000000000⟩,⟨937500000,968750000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0e63106c686b8832c630a630b185363531858c2990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULUUULLLL : Verified 1 ⟨⟨1139322916,1143880208⟩,⟨125000000,128906250⟩,⟨968750000,984375000⟩,⟨937500000,968750000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c686e063432c62635363131a990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULUUULLL : Verified 1 ⟨⟨1139322916,1143880208⟩,⟨125000000,128906250⟩,⟨968750000,1000000000⟩,⟨937500000,968750000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULULUULLULUUULLLU row1_ULUUUULUUUULULUULLULUUULLLL

end HeunSpectralTrees.Finite.High.Generated
