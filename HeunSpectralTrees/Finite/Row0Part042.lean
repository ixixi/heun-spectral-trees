module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLUULU : Verified 0 ⟨⟨900000000,937500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ed68634c70b1c26318132c76b8431a630358dac61318c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLUULLUU : Verified 0 ⟨⟨918750000,937500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨31250000,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c632d6370b58630b85b1c45c2c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLUULLUL : Verified 0 ⟨⟨918750000,937500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c7032d70870b843630b1c2831c298e14194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLUULLU : Verified 0 ⟨⟨918750000,937500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 3 row0_UUULULLULLUULLUU row0_UUULULLULLUULLUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLUULLL : Verified 0 ⟨⟨900000000,918750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c6c632e063436343858c2194c76319631b58c35adc2d60a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLUULL : Verified 0 ⟨⟨900000000,937500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 0 row0_UUULULLULLUULLU row0_UUULULLULLUULLL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLUUL : Verified 0 ⟨⟨900000000,937500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row0_UUULULLULLUULU row0_UUULULLULLUULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULLUL : Verified 0 ⟨⟨900000000,975000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6d7086b8434e0703630b1e43818c05a0c63630b185a631b1858c2d06)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated
