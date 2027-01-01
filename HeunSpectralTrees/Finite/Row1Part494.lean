module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULLULUUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨93750000,125000000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18ae3790c637197130b189c4584d5635b8c862b15b88b1a98c54dc4c626426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULLULUUULU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨62500000,93750000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c6e20c60630a638884e3630b185a62b185b18c098c614d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULLULUUULL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨62500000,93750000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c63190c62631597131818c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULLULUUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨62500000,93750000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULULUULLULUUULU row1_ULULUULLULUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULLULUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULULUULLULUUUU row1_ULULUULLULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULLULUUL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d0d70bc84e26318506318c6116c56b184262b5ec2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULLULUU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULULUULLULUUU row1_ULULUULLULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULLULUL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨62500000,125000000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6b4c632c630a6381c053718531ec2990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULLULU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨62500000,125000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULULUULLULUU row1_ULULUULLULUL

end HeunSpectralTrees.Finite.High.Generated
