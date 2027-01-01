module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUULUUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ef2c614d6a0c616b1a6b102c61630a6b10630b185318816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUULUUL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x188c2c636214c6170a0c61630a630b18502c7617b0a6b50630b18535a816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUULUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row4_UULUUULUUUULUUU row4_UULUUULUUUULUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUULULU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x188e32c4794c462162310a6d6a6b530f797b0a631bcb8de536b535a982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUULULLU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x188c42c6363194c4621631b1ca6c616a6b530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUULULLL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x188c42c463194c462162310a6d6a630b530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUULULL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULUUUULULLU row4_UULUUULUUUULULLL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUULUL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row4_UULUUULUUUULULU row4_UULUUULUUUULULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUULU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULUUUULUU row4_UULUUULUUUULUL

end HeunSpectralTrees.Finite.High.Generated
