module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLUUUUUU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ce20c7102c6263185071318814c573087318831c0a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLUUUUUL : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1cc2e2710e271631318884c57308730b89c422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLUUUUU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row2_UULUULLLUUUUUU row2_UULUULLLUUUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLUUUUL : Verified 2 ⟨⟨984375000,1019531250⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ac50c573084d62862b98426c687436b184358a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLUUUU : Verified 2 ⟨⟨984375000,1054687500⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row2_UULUULLLUUUUU row2_UULUULLLUUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLUUULUUU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4c62a0e263102c6a630b185063131858c2814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLUUULUUL : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4d630a0c626b18502c6a6313188863531858c2814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLUUULUU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULLLUUULUUU row2_UULUULLLUUULUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLUUULUL : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c4e22c6263110c626311631318884e271631318886313188b1a98d4422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLUUULU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row2_UULUULLLUUULUU row2_UULUULLLUUULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLUUULLU : Verified 2 ⟨⟨984375000,1019531250⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ac610c6173884c57308730b189c4426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLUUULLL : Verified 2 ⟨⟨984375000,1019531250⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c610c617138884c61713887138b1898c4426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLUUULL : Verified 2 ⟨⟨984375000,1019531250⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULLLUUULLU row2_UULUULLLUUULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLUUUL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row2_UULUULLLUUULU row2_UULUULLLUUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLUUU : Verified 2 ⟨⟨984375000,1054687500⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULLLUUUU row2_UULUULLLUUUL

end HeunSpectralTrees.Finite.High.Generated
