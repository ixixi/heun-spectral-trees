module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULLLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨218750000,250000000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c6271363190c60703631963431a1b181c0c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULLLLU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1af4f631a0c6a6b502c63631a631b18506b5b89c4c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULLLLL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c6a0c6363102d6a6b18d0631b5ac14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULLLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUULULLLLU row0_ULUUUULUUULULLLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULUUULULLLU row0_ULUUUULUUULULLLL

end HeunSpectralTrees.Finite.High.Generated
