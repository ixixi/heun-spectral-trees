module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUULLU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c8c627102c6246303181318816c624630318131881639235a1ad09c4c440b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUULLLU : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨93750000,109375000⟩,⟨812500000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c61630a6c62630b18532c62263035a136318131858c2990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUULLLL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨93750000,109375000⟩,⟨750000000,812500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c6a6c6263132c62631813631358c2990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUULLL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULLULUUUULLLU row0_ULUUUULLULUUUULLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUULL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULLULUUUULLU row0_ULUUUULLULUUUULLL

end HeunSpectralTrees.Finite.High.Generated
