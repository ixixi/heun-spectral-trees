module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUULUUUUU : Verified 4 ⟨⟨1012695312,1029296875⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ae0d702d786bc14c616318630b18c1630b1ac31858c60a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUULUUUUL : Verified 4 ⟨⟨1012695312,1029296875⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ad0d682d7186bc14c6163158630b1ac1630b58c2c31858c560a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUULUUUU : Verified 4 ⟨⟨1012695312,1029296875⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULLUUULUUUUU row4_UULUUULLUUULUUUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUULUUUL : Verified 4 ⟨⟨996093750,1012695312⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c4c626c626b530c62631063135a832c62631063135a8363131883189ad4192)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUULUUU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row4_UULUUULLUUULUUUU row4_UULUUULLUUULUUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUULUULUU : Verified 4 ⟨⟨1012695312,1029296875⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ae0d702d706b814c616318630b18c1630b18c31858c60a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUULUULUL : Verified 4 ⟨⟨1012695312,1029296875⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18d0d682d686b414c616318630b18c1630b1ac31858c60a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUULUULU : Verified 4 ⟨⟨1012695312,1029296875⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULLUUULUULUU row4_UULUUULLUUULUULUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUULUULL : Verified 4 ⟨⟨996093750,1012695312⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1cc626c626b530c62631063135a832c62631063135a83630318131a18d0992)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUULUUL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row4_UULUUULLUUULUULU row4_UULUUULLUUULUULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUULUU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row4_UULUUULLUUULUUU row4_UULUUULLUUULUUL

end HeunSpectralTrees.Finite.High.Generated
