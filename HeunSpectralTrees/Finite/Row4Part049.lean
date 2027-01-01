module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUULULUUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c6c632c6363194c6063630319631b18ca0c606163030a631b0b1818506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULULUULU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ac2c636390e261631b18884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULULUULL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc6e632c6263136313990c62636313196343181b1a18c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULULUUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row4_UULUULULUULU row4_UULUULULUULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUULULUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row4_UULUULULUUU row4_UULUULULUUL

end HeunSpectralTrees.Finite.High.Generated
