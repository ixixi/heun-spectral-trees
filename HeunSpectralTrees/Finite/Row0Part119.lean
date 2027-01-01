module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLULLU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x1f9cdce268a142)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLULLLU : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨125000000,156250000⟩,⟨812500000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1e71328e170a70b85378cbc650631b18d31c0d8c6068b18e65cc6232832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLULLLL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨125000000,156250000⟩,⟨750000000,812500000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1e7328c719638ca631b1ad071b18cb8d8c65318c658c632832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLULLL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUULLULLLU row0_ULUUUULUUULLULLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLULL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUULLULLU row0_ULUUUULUUULLULLL

end HeunSpectralTrees.Finite.High.Generated
