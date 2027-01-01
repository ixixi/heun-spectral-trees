module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULLLLLU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ac614e061634380a0c57030a7030b5a18c0506c686b1842635358c2832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULLLLLL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1d4c62a0ea6b1506c686b18c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULLLLL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULULLLLLU row1_ULUUUULULLLLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨109375000,125000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 1) (bits := 0x1)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULUUUUUUU : Verified 1 ⟨⟨1143880208,1148437500⟩,⟨121093750,125000000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 1) (bits := 0x1)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated
