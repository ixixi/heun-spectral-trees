module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULUUUUUU : Verified 3 ⟨⟨1073863636,1090909091⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c616c630b4c616a370b51a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULUUUUUL : Verified 3 ⟨⟨1056818181,1073863636⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2d0c6163086c6168630b18434c61708638b1843630b431c58c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULUUUUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row3_UULUUULLULUUUUUU row3_UULUUULLULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULUUUUL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c606222c60622631343189a116e6316313188b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULUUUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row3_UULUUULLULUUUUU row3_UULUUULLULUUUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULUUULU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨62500000,93750000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x188c61686c60630b8434d60630b436b031858c21a2eb75a6385b1c2d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULUUULL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨62500000,93750000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6e34c66231132e63990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULUUUL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨62500000,93750000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row3_UULUUULLULUUULU row3_UULUUULLULUUULL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULUUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨62500000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row3_UULUUULLULUUUU row3_UULUUULLULUUUL

end HeunSpectralTrees.Finite.High.Generated
