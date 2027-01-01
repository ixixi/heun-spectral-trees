module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULLUUU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨187500000,250000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c50e86fa796318d31e88631b0b18c698e434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULLUULUU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1d0c563084c63422c57b087138b1c698c642634318dec2110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULLUULUL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0d63084c63422c5730871b8b18d8c642634318dad6110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULLUULU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUULULLUULUU row0_ULUULULLUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULLUULL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨125000000,187500000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c2e30a7110e2571538886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULLUUL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨125000000,187500000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUULULLUULU row0_ULUULULLUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULLUU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULUULULLUUU row0_ULUULULLUUL

end HeunSpectralTrees.Finite.High.Generated
