module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLULLLUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨250000000,312500000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac616c61630b4e1630b630b185a0c61630a630b1853630b18531858c2982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLULLLUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨250000000,312500000⟩,⟨750000000,875000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c6b4c6363185a0c63631a631b18ad02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLULLLU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULULLULLLUU row0_ULUUULULLULLLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLULLLLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨250000000,312500000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d6e1630b4c630b630b185a0c6302631853631853158c2982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLULLLLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨250000000,312500000⟩,⟨750000000,875000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c6c634c63631a0f631a631b18d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLULLLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULULLULLLLU row0_ULUUULULLULLLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLULLL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULULLULLLU row0_ULUUULULLULLLL

end HeunSpectralTrees.Finite.High.Generated
