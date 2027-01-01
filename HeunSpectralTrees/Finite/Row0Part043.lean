module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLLUUU : Verified 0 ⟨⟨937500000,975000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ec70c6163630b184c7630b1a63b1858d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLLUULUU : Verified 0 ⟨⟨956250000,975000000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c77084e063016c6170b635318586383de0b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLLUULUL : Verified 0 ⟨⟨937500000,956250000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c710c7016d6b70b858630b1c432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLLUULU : Verified 0 ⟨⟨937500000,975000000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 0 row0_UUULULLULLLUULUU row0_UUULULLULLLUULUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLLUULL : Verified 0 ⟨⟨937500000,975000000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec6c61630c636303631d318582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLLUUL : Verified 0 ⟨⟨937500000,975000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 2 row0_UUULULLULLLUULU row0_UUULULLULLLUULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLLUU : Verified 0 ⟨⟨937500000,975000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row0_UUULULLULLLUUU row0_UUULULLULLLUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLLULU : Verified 0 ⟨⟨900000000,937500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c634f70b1a0f63031a63b1858d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLLULL : Verified 0 ⟨⟨900000000,937500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ec632e363036381b5a194c6371b196b8c3185b818d0dc2c610ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLLUL : Verified 0 ⟨⟨900000000,937500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row0_UUULULLULLLULU row0_UUULULLULLLULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLLU : Verified 0 ⟨⟨900000000,975000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row0_UUULULLULLLUU row0_UUULULLULLLUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLLL : Verified 0 ⟨⟨900000000,975000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c6063194e16380a6c63631b18ca70b818c6530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLL : Verified 0 ⟨⟨900000000,975000000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row0_UUULULLULLLU row0_UUULULLULLLL

end HeunSpectralTrees.Finite.High.Generated
