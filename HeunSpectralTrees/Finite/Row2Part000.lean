module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UUUU : Verified 2 ⟨⟨843750000,1125000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 10) (bits := 0x1c50e8638a13087034f02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULUUU : Verified 2 ⟨⟨843750000,1125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ac50e710701630)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULUUL : Verified 2 ⟨⟨843750000,1125000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 10) (bits := 0x1d4d62ba0c7102c577130b187030b5b1c098c058ac26314358a18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULUU : Verified 2 ⟨⟨843750000,1125000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row2_UUULUUU row2_UUULUUL

set_option maxHeartbeats 20000000 in
theorem row2_UUULUL : Verified 2 ⟨⟨843750000,1125000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c50c61635c380a0c713082)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULU : Verified 2 ⟨⟨843750000,1125000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row2_UUULUU row2_UUULUL

end HeunSpectralTrees.Finite.High.Generated
