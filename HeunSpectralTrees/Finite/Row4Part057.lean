module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLULUULUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2e14d620c61630a630b1502c616310a70b50630b18531858c2816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLULUULUL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c614c6170a0d62a62b18502c616230a630b185062b18431858c2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLULUULU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row4_UULUULLULUULUU row4_UULUULLULUULUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLULUULLU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac54c61630a0c6a62b18502c61630a7030b18506b1531858c2816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLULUULLL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1d4d630a0e263502c6a630b185071358a816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLULUULL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row4_UULUULLULUULLU row4_UULUULLULUULLL

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLULUUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row4_UULUULLULUULU row4_UULUULLULUULL

end HeunSpectralTrees.Finite.High.Generated
