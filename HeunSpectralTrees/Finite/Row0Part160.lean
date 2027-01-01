module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULUUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨218750000,250000000⟩,⟨625000000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e2c63a63110c631a631163431a1318e884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULUUUULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,218750000⟩,⟨687500000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac50c563084c686b422c617b087b0bde426b18c318d8c2110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULUUUULL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,218750000⟩,⟨625000000,687500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d684c7022d62862b184263435a110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULUUUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,218750000⟩,⟨625000000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULULULUUUULU row0_ULUUUULULULUUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULULULUUUUU row0_ULUUUULULULUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULUUULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨218750000,250000000⟩,⟨625000000,750000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c632f631a63110c7631a6319631b18d3189c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULUUULLU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,218750000⟩,⟨687500000,750000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ae30e363184c686b422c617b08630bde427b18c318d8c6110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULUUULLL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,218750000⟩,⟨625000000,687500000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d684f63022d631871b184263435e110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULUUULL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,218750000⟩,⟨625000000,750000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULULULUUULLU row0_ULUUUULULULUUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULUUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULULULUUULU row0_ULUUUULULULUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULULULUUUU row0_ULUUUULULULUUUL

end HeunSpectralTrees.Finite.High.Generated
