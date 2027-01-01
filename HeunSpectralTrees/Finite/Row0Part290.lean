module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLUUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1c626311b188d36313188d8c469a28)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLUULUUUU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c617086c60630b18434d68630b18436b431858c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLUULUUUL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0d7086c60630b18434c68630b18436b431858c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLUULUUU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLLLUULUUUU row0_ULUUULLLLUULUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLUULUULU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0d686c606b8434c606b4363431858c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLUULUULL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0d686c606b434c606b4363035a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLUULUUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLLLUULUULU row0_ULUUULLLLUULUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLUULUU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLLLUULUUU row0_ULUUULLLLUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLUULUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6e32e363194e371a631b18d10c63631a6313189971b8d31898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLUULU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULLLLUULUU row0_ULUUULLLLUULUL

end HeunSpectralTrees.Finite.High.Generated
