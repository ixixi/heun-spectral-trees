module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUULULLUU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨78125000,93750000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ee30e37184e371871b18c22c6b63898635b58c2c1635b1c2c31adac6160a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUULULLUL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨62500000,78125000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0c604c6a6b8502e46311b188d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUULULLU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨62500000,93750000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULLUULULLUU row2_UULUUULLUULULLUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUULULLL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨62500000,93750000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c4e702c63110e0702631b18d170b1c05b858e02d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUULULL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨62500000,93750000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULLUULULLU row2_UULUUULLUULULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUULLUUUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨109375000,125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1cc0c602e26873816c71738b0e607341631383189c0b638b898c4584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUULLUUUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨93750000,109375000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x188e602e6073016c4730171303189a0b4e1630b630b185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUULLUUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULLUULLUUUU row2_UULUUULLUULLUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUULLUUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x188c716d68623180b2e16310b70b43118c0594c6b635a70b185b858c2d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUULLUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULLUULLUUU row2_UULUUULLUULLUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUULLUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨62500000,93750000⟩,⟨500000000,625000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x1c70b6385a631b9c8cbd188e6065328)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUULLU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨62500000,125000000⟩,⟨500000000,625000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULLUULLUU row2_UULUUULLUULLUL

end HeunSpectralTrees.Finite.High.Generated
