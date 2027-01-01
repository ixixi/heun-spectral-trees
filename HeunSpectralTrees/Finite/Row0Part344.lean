module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLULUUUU : Verified 0 ⟨⟨937500000,975000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ac70d636b184c63634381a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLULUUUL : Verified 0 ⟨⟨937500000,975000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c606c616b630b18584c606303630b184358c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLULUUU : Verified 0 ⟨⟨937500000,975000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row0_ULULULLULUUUU row0_ULULULLULUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLULUUL : Verified 0 ⟨⟨900000000,937500000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ef0c636b584c63638431a1a2c6863b18c2631b1d8e116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLULUU : Verified 0 ⟨⟨900000000,975000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row0_ULULULLULUUU row0_ULULULLULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLULUL : Verified 0 ⟨⟨900000000,975000000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1af794c61631b18ca0e271178138886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLULU : Verified 0 ⟨⟨900000000,975000000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULULULLULUU row0_ULULULLULUL

end HeunSpectralTrees.Finite.High.Generated
