module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUULUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨500000000,625000000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263110e6173086c62711631388862b8832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUULUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨500000000,625000000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac54d630a0c563086c6a6b506b432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUULUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row0_UUULUULLUULUUU row0_UUULUULLUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUULUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1cc2e710d6286c636b1863032c6271163131888630b1843630b1b89c4435a194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUULU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 0 row0_UUULUULLUULUU row0_UUULUULLUULUL

end HeunSpectralTrees.Finite.High.Generated
