module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULUULUUU : Verified 3 ⟨⟨1039772726,1056818181⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d63086c686b18434d6308630b184370b18431858c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULUULUUL : Verified 3 ⟨⟨1022727272,1039772726⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c686c6063434c68634363435a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULUULUU : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row3_UULUUULLULUULUUU row3_UULUUULLULUULUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULUULUL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634c703703181a2c630363035c1963181b1818d0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULUULU : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row3_UULUUULLULUULUU row3_UULUUULLULUULUL

end HeunSpectralTrees.Finite.High.Generated
