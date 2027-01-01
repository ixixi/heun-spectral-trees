module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLUUUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨437500000,500000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc2e710c56286c62631163131888730b98434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLUUUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨375000000,437500000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4e2e27110e7063016c70263116318d31e886313188389c40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLUUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULULLUUUUU row0_ULUUULULLUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLUUULU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨437500000,500000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610d686e27116313888630b18434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLUUULL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨375000000,437500000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc2e710c6163086c626311631318887138b89c434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLUUUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULULLUUULU row0_ULUUULULLUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLUUU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULULLUUUU row0_ULUUULULLUUUL

end HeunSpectralTrees.Finite.High.Generated
