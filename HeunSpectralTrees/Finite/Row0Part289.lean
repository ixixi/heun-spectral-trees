module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLUUUUUUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4d686b422e607302630b1c431c58e2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLUUUUUUL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c604e170870b8426d68630b18436b431858c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLUUUUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLLLUUUUUUU row0_ULUUULLLLUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLUUUUULU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e606d68630b18432c73036b431858c2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLUUUUULL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0e17086c6070b8434c68630b18436b431858c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLUUUUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLLLUUUUULU row0_ULUUULLLLUUUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLUUUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLLLUUUUUU row0_ULUUULLLLUUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLUUUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6e34e371a2c70b6385a0c716313188b631385c2984)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLUUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULLLLUUUUU row0_ULUUULLLLUUUUL

end HeunSpectralTrees.Finite.High.Generated
