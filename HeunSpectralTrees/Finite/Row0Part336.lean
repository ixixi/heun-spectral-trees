module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULUULUUUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c617030a6c61630a7030b1818c0530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULUULUUUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c63036318194c630363181a63181b18c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULUULUUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨125000000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULULULULUULUUUU row0_ULULULULUULUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULUULUUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨125000000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6e32c6363194c636319631b18ca0d6b630b185a6b185b1858c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULUULUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULULULULUULUUU row0_ULULULULUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULUULULU : Verified 0 ⟨⟨975000000,1012500000⟩,⟨125000000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c632c6363194c6363196381b18ca0c5630a630b1853630b18531858c2982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULUULULL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨125000000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e37194e379631b18ca0c636b5a635b58ad02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULUULUL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULULULULUULULU row0_ULULULULUULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULUULU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULULULULUULUU row0_ULULULULUULUL

end HeunSpectralTrees.Finite.High.Generated
