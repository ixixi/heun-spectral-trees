module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUUUULUU : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨109375000,125000000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d684d686b422d686b18426b4358a110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUUUULUL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨109375000,125000000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c604c6063022c686b4263435a110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUUUULU : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨109375000,125000000⟩,⟨937500000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULLULUUUUUULUU row0_ULUUUULLULUUUUUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUUUULL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨109375000,125000000⟩,⟨875000000,937500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac604c63022c606302630318110c61634263031811630b18531a1ad0886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULUUUUUUL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULLULUUUUUULU row0_ULUUUULLULUUUUUULL

end HeunSpectralTrees.Finite.High.Generated
