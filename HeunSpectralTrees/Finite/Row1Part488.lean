module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUUUULUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e0c2c6263150638814c7061631318c0831c0a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUUUULUULUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨437500000,500000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c2c6863014c6163ca0c5630a630b18502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUUUULUULUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨437500000,500000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c6163084e17b020e0630a630b18502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUUUULUULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨437500000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULULUULUUUULUULUU row1_ULULUULUUUULUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUUUULUULL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨375000000,437500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c684e20e263102c630a635071318816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUUUULUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULULUULUUUULUULU row1_ULULUULUUUULUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUUUULUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULULUULUUUULUUU row1_ULULUULUUUULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUUUULULU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨156250000,187500000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c0d7284e06b9426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUUUULULL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,156250000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18ae2610c56313086c62617031a13188863138ba1ac5098e04434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUUUULUL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULULUULUUUULULU row1_ULULUULUUUULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUUUULU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULULUULUUUULUU row1_ULULUULUUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUUUULL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨125000000,187500000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d7b084c63730380bda185a0c6363818d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUUUUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨125000000,187500000⟩,⟨250000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULULUULUUUULU row1_ULULUULUUUULL

end HeunSpectralTrees.Finite.High.Generated
