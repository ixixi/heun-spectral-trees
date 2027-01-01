module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLLUUU : Verified 0 ⟨⟨900000000,975000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c604c63022c60616c6302631811713180b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLLUUL : Verified 0 ⟨⟨900000000,975000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ee0634c7027132c6363031a63181318990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLLUU : Verified 0 ⟨⟨900000000,975000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row0_UUULULLLLUUU row0_UUULULLLLUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLLULUUU : Verified 0 ⟨⟨937500000,975000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c6363184d786b1b858c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLLULUUL : Verified 0 ⟨⟨937500000,975000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ec630c6363182c6170b630b18586380b185b818c058c2c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLLULUU : Verified 0 ⟨⟨937500000,975000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row0_UUULULLLLULUUU row0_UUULULLLLULUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLLULUL : Verified 0 ⟨⟨900000000,937500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18f0f6382c6370b18631b1a18c2c14c6063b1c263031d8c6116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLLULU : Verified 0 ⟨⟨900000000,975000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row0_UUULULLLLULUU row0_UUULULLLLULUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLLULLU : Verified 0 ⟨⟨937500000,975000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d0d782c6363c86b1b185ac14c6070b1842630318d8c6116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLLULLL : Verified 0 ⟨⟨900000000,937500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c602f6318631b18c14c63427031c2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLLULL : Verified 0 ⟨⟨900000000,975000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row0_UUULULLLLULLU row0_UUULULLLLULLL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLLUL : Verified 0 ⟨⟨900000000,975000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row0_UUULULLLLULU row0_UUULULLLLULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLLU : Verified 0 ⟨⟨900000000,975000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row0_UUULULLLLUU row0_UUULULLLLUL

end HeunSpectralTrees.Finite.High.Generated
