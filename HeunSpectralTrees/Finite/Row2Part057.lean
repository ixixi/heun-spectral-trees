module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLULUUUU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c626c630b0e3631a631358c2982c630b63185863131c5b1858c602c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLULUUUL : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4e0620c6371a6385b8d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLULUUU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULLLULUUUU row2_UULUULLLULUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLULUUL : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c2d4c6310c663116238c8638cb1c6422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLULUU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row2_UULUULLLULUUU row2_UULUULLLULUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLULULU : Verified 2 ⟨⟨984375000,1019531250⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2e710c716318884c62631163531c68863131c68b18c2dcc626426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLULULL : Verified 2 ⟨⟨984375000,1019531250⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c2e10e1684c60631318c163038dc60a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLULUL : Verified 2 ⟨⟨984375000,1019531250⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULLLULULU row2_UULUULLLULULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLULU : Verified 2 ⟨⟨984375000,1054687500⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 0 row2_UULUULLLULUU row2_UULUULLLULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLULL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0c0c60631318816303189e6082)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLUL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨0,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULLLULU row2_UULUULLLULL

end HeunSpectralTrees.Finite.High.Generated
