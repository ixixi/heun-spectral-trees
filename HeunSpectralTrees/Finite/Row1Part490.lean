module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUULUUUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨93750000,125000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1c6362385a70b1885318858c6029a42)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUULUUUULU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨93750000,125000000⟩,⟨437500000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0d684c606b426d630262b1a132c470b6303885a6b4358c2135a18ac610990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUULUUUULL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨93750000,125000000⟩,⟨375000000,437500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c70a6e263432e36385a63181318c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUULUUUUL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨93750000,125000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULULUULUULUUUULU row1_ULULUULUULUUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUULUUUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨93750000,125000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULULUULUULUUUUU row1_ULULUULUULUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUULUUULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨93750000,125000000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1f631a6311311c29a28)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUULUUULL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨93750000,125000000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2e27116c71a71318990c62631163181318a8b7131889b18c098c0d684c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUULUUUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨93750000,125000000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULULUULUULUUULU row1_ULULUULUULUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUULUUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨93750000,125000000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULULUULUULUUUU row1_ULULUULUULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUULUUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨62500000,93750000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x1e2638d2638d3e58e3293288)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUULUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULULUULUULUUU row1_ULULUULUULUUL

end HeunSpectralTrees.Finite.High.Generated
