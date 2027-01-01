module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUUULUUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0c632d6308638194d628630b1842631b18d8c6110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUUULUUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0f2d6863194c6863196b8431c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUUULUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULULUULLUUULUUU row0_ULULUULLUUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUUULUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac50c616b084d63086b0b189c6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUUULU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨93750000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUULLUUULUU row0_ULULUULLUUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUUULL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨93750000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0d684c686b18426c617030a630b181c650630b1818c65318185ad0c632834)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUUUL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨93750000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULULUULLUUULU row0_ULULUULLUUULL

end HeunSpectralTrees.Finite.High.Generated
