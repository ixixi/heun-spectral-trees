module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUUUUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨687500000,750000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2c610c77963b1c84c60630a6e70630163b1c31dc40a630b18530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUUUUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨625000000,687500000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1cf0c702c763863b1c14c61630a6e27107388163b18c31d8e0a630b1818530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUUUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row0_UUULUULLUUUUU row0_UUULUULLUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUUULUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨687500000,750000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c4e22e27110c6163086c62713631399631389b189cc84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUUULUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨625000000,687500000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c4c6c62730e263713182c630a63136318531898631389b18a9c4c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUUULUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  exact Verified.join 1 row0_UUULUULLUUULUUU row0_UUULUULLUUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUUULULU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨687500000,750000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ce22e27110c6163086c6263117138b6313188b89c584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUUULULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨625000000,687500000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c4c6e632e263713190c627136313899635389b189c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUUULUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  exact Verified.join 1 row0_UUULUULLUUULULU row0_UUULUULLUUULULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUUULU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  exact Verified.join 0 row0_UUULUULLUUULUU row0_UUULUULLUUULUL

end HeunSpectralTrees.Finite.High.Generated
