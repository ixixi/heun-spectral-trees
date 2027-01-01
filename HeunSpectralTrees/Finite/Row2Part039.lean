module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULUULUUU : Verified 2 ⟨⟨1037109375,1054687500⟩,⟨78125000,93750000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4d6a0d7a71b8d02c6b6b18986b89b98c4c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULUULUUL : Verified 2 ⟨⟨1019531250,1037109375⟩,⟨78125000,93750000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1c4c620c6063422c626318631b1ac14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULUULUU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨78125000,93750000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULLULUULUUU row2_UULUUULLULUULUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULUULUL : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨78125000,93750000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0c732c6063194e70631819638318c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULUULU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨78125000,93750000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULLULUULUU row2_UULUUULLULUULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULUULLU : Verified 2 ⟨⟨1037109375,1054687500⟩,⟨62500000,78125000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c602c63014e631063131881713ac38d8e160a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULUULLL : Verified 2 ⟨⟨1019531250,1037109375⟩,⟨62500000,78125000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18e02c6873816c6163439c40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULUULL : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨62500000,78125000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULLULUULLU row2_UULUUULLULUULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULUUL : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULLULUULU row2_UULUUULLULUULL

end HeunSpectralTrees.Finite.High.Generated
