module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULLUULLUUUU : Verified 1 ⟨⟨802083333,875000000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c6d63084f70381a2e0630b6b184381c05a70381b58c21ac610d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULLUULLUUUL : Verified 1 ⟨⟨802083333,875000000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18f2c61630b4c617031a0a70380b1c218c610530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULLUULLUUU : Verified 1 ⟨⟨802083333,875000000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULLUULLUUUU row1_ULLUULLUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULLUULLUUL : Verified 1 ⟨⟨802083333,875000000⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1c4e37031c21a2e0631c0a70358c4131c058e0e7102990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULLUULLUU : Verified 1 ⟨⟨802083333,875000000⟩,⟨0,125000000⟩,⟨750000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULLUULLUUU row1_ULLUULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULLUULLUL : Verified 1 ⟨⟨802083333,875000000⟩,⟨0,125000000⟩,⟨500000000,750000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1d4c78ca0e3631ad0634b5c6f2832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULLUULLU : Verified 1 ⟨⟨802083333,875000000⟩,⟨0,125000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULLUULLUU row1_ULLUULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULLUULLL : Verified 1 ⟨⟨729166666,802083333⟩,⟨0,125000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c6b2e263c68871b18f283185e34fa2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULLUULL : Verified 1 ⟨⟨729166666,875000000⟩,⟨0,125000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULLUULLU row1_ULLUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULLUL : Verified 1 ⟨⟨729166666,875000000⟩,⟨0,500000000⟩,⟨0,500000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1d0f978cb8dac84c7bd8c6426358c213702b2)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated
