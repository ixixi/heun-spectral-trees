module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUUULUUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x188c46c46234d68631a2c637a631bd10c4623623185a6b4318d163bd3da886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUUULUULU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e20c606234c6063022c63631a6231d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUUULUULL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e20c602c6063036b414c63631a630318d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUUULUUL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row3_UULUUULUUUULUULU row3_UULUUULUUUULUULL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUUULUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row3_UULUUULUUUULUUU row3_UULUUULUUUULUUL

end HeunSpectralTrees.Finite.High.Generated
