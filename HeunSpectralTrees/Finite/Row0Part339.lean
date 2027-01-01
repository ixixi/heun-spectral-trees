module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLUUUUUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0e17084c70363181a2c630363181a63181b18c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLUUUUUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c6c634c63631a2c636b42631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLUUUUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULULULULLUUUUUU row0_ULULULULLUUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLUUUUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c604c6063022c60630263035a110c6063026b435a11630318135a1ad0884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLUUUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULULULULLUUUUU row0_ULULULULLUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLUUULU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c61630a0c6263038d16313181c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLUUULL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4c622c6263110c626311631318884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLUUUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row0_ULULULULLUUULU row0_ULULULULLUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULLUUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULULULULLUUUU row0_ULULULULLUUUL

end HeunSpectralTrees.Finite.High.Generated
