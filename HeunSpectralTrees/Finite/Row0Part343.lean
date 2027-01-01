module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLUUU : Verified 0 ⟨⟨900000000,975000000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1cc2d6e26162b0c6342638117130b63035a1318c08b189c4584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLUULUU : Verified 0 ⟨⟨937500000,975000000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0e02e0616e27106b1c16b883180b4d68703630b1843185a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLUULUL : Verified 0 ⟨⟨900000000,937500000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c616c70630163030b4c60636b143185a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLUULU : Verified 0 ⟨⟨900000000,975000000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULULULLUULUU row0_ULULULLUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLUULL : Verified 0 ⟨⟨900000000,975000000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac634c7630b15a0c63a7b18d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLUUL : Verified 0 ⟨⟨900000000,975000000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULULULLUULU row0_ULULULLUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLUU : Verified 0 ⟨⟨900000000,975000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULULULLUUU row0_ULULULLUUL

end HeunSpectralTrees.Finite.High.Generated
