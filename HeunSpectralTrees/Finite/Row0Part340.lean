module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLUULUU : Verified 0 ⟨⟨975000000,1012500000⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18f2c6363194c60719631b18ca0d686b42631b18d16b4385c21318d8c606884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLUULUL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c604c63022c6302630318110c60630263035a11630318135a1ad0884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLUULU : Verified 0 ⟨⟨975000000,1012500000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULULULULLUULUU row0_ULULULULLUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLUULLU : Verified 0 ⟨⟨975000000,1012500000⟩,⟨62500000,125000000⟩,⟨875000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263110c61638ca63131c6882)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLUULLL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨62500000,125000000⟩,⟨750000000,875000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c2c614c6263110c61630a630b18502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLUULL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULULULULLUULLU row0_ULULULULLUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLUUL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULULULULLUULU row0_ULULULULLUULL

end HeunSpectralTrees.Finite.High.Generated
