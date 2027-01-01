module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULUUUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c0c684c626c60634263132c606b184263813630358c21318990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULUUULUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨937500000,1000000000⟩,⟨750000000,1000000000⟩,⟨31250000,62500000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c2c610c763963b18c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULUUULUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨937500000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2e16c61630b0c627036381389963181389b18c098c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULUUULUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨937500000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 3 row1_UULUULUULUUULUUU row1_UULUULUULUUULUUL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULUUULUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨875000000,937500000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x18ec72c763190e263631319631389b1c09c4c84c61630863b1cb1d8e426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULUUULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 1 row1_UULUULUULUUULUU row1_UULUULUULUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULUUULLU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨937500000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2d6c616b0e263713197131b1898c84c616308631cb1d8e426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULUUULLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨875000000,937500000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18f2f6390c6363197131b898c84d708630b18e426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULUUULL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 1 row1_UULUULUULUUULLU row1_UULUULUULUUULLL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULUUUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 0 row1_UULUULUULUUULU row1_UULUULUULUUULL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULUUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row1_UULUULUULUUUU row1_UULUULUULUUUL

end HeunSpectralTrees.Finite.High.Generated
