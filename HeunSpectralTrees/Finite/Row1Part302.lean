module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUUULULUU : Verified 1 ⟨⟨1116536457,1121093749⟩,⟨109375000,117187500⟩,⟨937500000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d686c686b832d6871318836b83898c4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUUULULUL : Verified 1 ⟨⟨1111979166,1116536457⟩,⟨109375000,117187500⟩,⟨937500000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c4c606e263032c60634363031a194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUUULULU : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨109375000,117187500⟩,⟨937500000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUUUUULUUUULULUU row1_ULUUUULLUUUUULUUUULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUUULULL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨109375000,117187500⟩,⟨937500000,1000000000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c63638194c7036381963181b818d0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUUULUL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨109375000,117187500⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUUUUULUUUULULU row1_ULUUUULLUUUUULUUUULULL

end HeunSpectralTrees.Finite.High.Generated
