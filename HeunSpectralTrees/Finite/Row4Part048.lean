module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUULUULUUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e0c2d707014e707117131883180a0c63107031422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULUULUUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e0e02e7063014c5630a2e70630171383180a630b18510)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULUULUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row4_UULUULUULUUU row4_UULUULUULUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUULUULUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c562a0c6261631318884c71071318422e2713087130b1898427031c116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULUULU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row4_UULUULUULUU row4_UULUULUULUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUULUULL : Verified 4 ⟨⟨929687500,996093750⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c70c762b584c7631c22d62a630b818507131c0816315315c0c2839c40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULUUL : Verified 4 ⟨⟨929687500,1062500000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row4_UULUULUULU row4_UULUULUULL

end HeunSpectralTrees.Finite.High.Generated
