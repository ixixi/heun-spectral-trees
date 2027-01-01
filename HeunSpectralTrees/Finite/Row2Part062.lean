module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULULULLLUUU : Verified 2 ⟨⟨914062500,984375000⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c0c604c71271318d02c6263106389b1c2c31ad8e16110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULULULLLUUL : Verified 2 ⟨⟨914062500,984375000⟩,⟨31250000,62500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ac7014c63827038d8e16110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULULULLLUU : Verified 2 ⟨⟨914062500,984375000⟩,⟨31250000,62500000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row2_UULULULLLUUU row2_UULULULLLUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULULULLLUL : Verified 2 ⟨⟨914062500,984375000⟩,⟨0,31250000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c2c73814e6311639c0a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULULULLLU : Verified 2 ⟨⟨914062500,984375000⟩,⟨0,62500000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULULULLLUU row2_UULULULLLUL

set_option maxHeartbeats 20000000 in
theorem row2_UULULULLLL : Verified 2 ⟨⟨843750000,914062500⟩,⟨0,62500000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c0e1638084f086380b1c41ce20422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULULULLL : Verified 2 ⟨⟨843750000,984375000⟩,⟨0,62500000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row2_UULULULLLU row2_UULULULLLL

set_option maxHeartbeats 20000000 in
theorem row2_UULULLUUU : Verified 2 ⟨⟨843750000,984375000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ae0614c76163431b81ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULULLUUL : Verified 2 ⟨⟨843750000,984375000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x18c2d63507c14c763150631c162bd853d858c6c728358d8d4e260a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULULLUU : Verified 2 ⟨⟨843750000,984375000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row2_UULULLUUU row2_UULULLUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULULLULUUU : Verified 2 ⟨⟨914062500,984375000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4d631a0c626b1d02d6350638816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULULLULUUL : Verified 2 ⟨⟨914062500,984375000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c6c56b4c6162b630b185a0c6a7136b185318a982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULULLULUU : Verified 2 ⟨⟨914062500,984375000⟩,⟨250000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row2_UULULLULUUU row2_UULULLULUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULULLULUL : Verified 2 ⟨⟨914062500,984375000⟩,⟨250000000,500000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c6d631a0c7107432c61713c87030b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULULLULU : Verified 2 ⟨⟨914062500,984375000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row2_UULULLULUU row2_UULULLULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULULLULL : Verified 2 ⟨⟨843750000,914062500⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ad690c77131587b98c14e8636b5a43185a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULULLUL : Verified 2 ⟨⟨843750000,984375000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row2_UULULLULU row2_UULULLULL

set_option maxHeartbeats 20000000 in
theorem row2_UULULLU : Verified 2 ⟨⟨843750000,984375000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row2_UULULLUU row2_UULULLUL

end HeunSpectralTrees.Finite.High.Generated
