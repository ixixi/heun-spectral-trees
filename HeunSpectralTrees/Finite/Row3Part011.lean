module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLULUUUUUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622e63116e87026bc31e1170313a1c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLULUUUUUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e14c797b18ca0e71163cbd8c6506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLULUUUUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩,⟨62500000,125000000⟩⟩ := by
  exact Verified.join 2 row3_UUULLLULUUUUUU row3_UUULLLULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLULUUUUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2e16d70a7388b0c71630b6313188b98c4584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLULUUUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩,⟨62500000,125000000⟩⟩ := by
  exact Verified.join 1 row3_UUULLLULUUUUU row3_UUULLLULUUUUL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLULUUULUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18f2c763c14c627b8116c78638197318c3d8c60a638381c0cb1e1ec630530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLULUUULUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac614e7116c63197031c0a631318dc08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLULUUULU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 1 row3_UUULLLULUUULUU row3_UUULLLULUUULUL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLULUUULL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ae16f0a638530ea6b1e506385385ec632832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLULUUUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 2 row3_UUULLLULUUULU row3_UUULLLULUUULL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLULUUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row3_UUULLLULUUUU row3_UUULLLULUUUL

end HeunSpectralTrees.Finite.High.Generated
