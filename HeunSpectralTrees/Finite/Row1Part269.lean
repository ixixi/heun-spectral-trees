module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUUULUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,187500000⟩,⟨687500000,750000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac56d630b4f7971bca0d606b426b435a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUUULUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,187500000⟩,⟨687500000,750000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac56c5630b4d62b62b185a0c6a6b50635358a832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUUULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨687500000,750000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULULLUUULUU row1_ULUUUULULULLUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUUULL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨625000000,687500000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c6b0d6b6b584d62862b18422c6b63086b5bde426303181b1818c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULULULLUUULU row1_ULUUUULULULLUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUULUUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨687500000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c614c6a2c6263110c61630a6b18506b185318a816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUULUUUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,140625000⟩,⟨687500000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1d2c63094f10c726313581178886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUULUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,156250000⟩,⟨687500000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULULULLUULUUUU row1_ULUUUULULULLUULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUULUUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,156250000⟩,⟨625000000,687500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ec632c630e3638997c84c62710631811631318831818c08b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLUULUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULULULLUULUUU row1_ULUUUULULULLUULUUL

end HeunSpectralTrees.Finite.High.Generated
