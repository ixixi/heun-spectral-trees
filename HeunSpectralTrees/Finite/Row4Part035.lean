module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUULLUUUU : Verified 4 ⟨⟨1012695312,1029296875⟩,⟨31250000,62500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x1d0f132c6a6b185d0e029871389ac614190e171388b7138b818c6109c0e84582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUULLUUUL : Verified 4 ⟨⟨1012695312,1029296875⟩,⟨31250000,62500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ce22e6b1850631c0990c61630a63131858c2982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUULLUUU : Verified 4 ⟨⟨1012695312,1029296875⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row4_UULUUULLUULLUUUU row4_UULUUULLUULLUUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUULLUUL : Verified 4 ⟨⟨996093750,1012695312⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e10d7084e2638870b9c4422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUULLUU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row4_UULUUULLUULLUUU row4_UULUUULLUULLUUL

end HeunSpectralTrees.Finite.High.Generated
