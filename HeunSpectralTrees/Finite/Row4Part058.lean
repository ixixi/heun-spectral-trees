module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLULULUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,250000000⟩,⟨625000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc0c626302d6270631318816c627163388631388b1898c4432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLULULUL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,250000000⟩,⟨500000000,625000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c622e63110c6a631063135a816e7163138863138b189c4432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLULULU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row4_UULUULLULULUU row4_UULUULLULULUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLULULLU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨125000000,250000000⟩,⟨625000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2c627110c6263116b5318886e7063817318835c0b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLULULLL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨125000000,250000000⟩,⟨500000000,625000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d2e710e271635318886c626311631388b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLULULL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row4_UULUULLULULLU row4_UULUULLULULLL

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLULUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row4_UULUULLULULU row4_UULUULLULULL

end HeunSpectralTrees.Finite.High.Generated
