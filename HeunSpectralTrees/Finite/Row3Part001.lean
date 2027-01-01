module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUUULUUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c61630a0c61636302630b1b18102)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUUULUULU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c602c616c7963084c663163318870b184370b843181a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUUULUULL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c602c616d68630b4e6317318870b843630b1843181a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUUULUUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 0 row3_UUULLUUULUULU row3_UUULLUUULUULL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUUULUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row3_UUULLUUULUUU row3_UUULLUUULUUL

end HeunSpectralTrees.Finite.High.Generated
