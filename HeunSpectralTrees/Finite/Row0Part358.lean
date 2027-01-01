module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULUULUUU : Verified 0 ⟨⟨825000000,900000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0f2f631863194f786319631b89c4c31818c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULUULUULU : Verified 0 ⟨⟨862500000,900000000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4c62a0c6363182c61630a630bde5062b15b1898c4c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULUULUULL : Verified 0 ⟨⟨825000000,862500000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e30c682c6a6b185071b18c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULUULUUL : Verified 0 ⟨⟨825000000,900000000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULLUULUULUULU row0_ULLUULUULUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULUULUU : Verified 0 ⟨⟨825000000,900000000⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULLUULUULUUU row0_ULLUULUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULUULULU : Verified 0 ⟨⟨825000000,900000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac616c687030b4c68630b630b18431c18c05a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULUULULL : Verified 0 ⟨⟨825000000,900000000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d0e02e363187b8c14e363107b8c16389b898c4c31ad8e260a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULUULUL : Verified 0 ⟨⟨825000000,900000000⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row0_ULLUULUULULU row0_ULLUULUULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULUULU : Verified 0 ⟨⟨825000000,900000000⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULLUULUULUU row0_ULLUULUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULUULL : Verified 0 ⟨⟨825000000,900000000⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c6c61630b4c62b70380b1a18c05a0f1a631ad0718531ec2832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULUUL : Verified 0 ⟨⟨825000000,900000000⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULLUULUULU row0_ULLUULUULL

end HeunSpectralTrees.Finite.High.Generated
