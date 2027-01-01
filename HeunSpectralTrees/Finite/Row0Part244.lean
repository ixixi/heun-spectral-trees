module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUUULLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨218750000,250000000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c60630363190c606303631963431a1b1818c0c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUUULLLU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad4d7a0c6863432d71371318986b435c194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUUULLLL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c6c6a0e063032c6b6b5863031a194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUUULLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLUUUUUULLLU row0_ULUUULLUUUUUULLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUUUULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLUUUUUULLU row0_ULUUULLUUUUUULLL

end HeunSpectralTrees.Finite.High.Generated
