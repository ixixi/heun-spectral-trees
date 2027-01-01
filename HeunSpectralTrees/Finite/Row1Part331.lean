module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULLUULUU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨109375000,125000000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c6063026e070263031a132d7063131883630318135a1ad0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULLUULUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨109375000,125000000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c6063026c6270318132c626303181370318131a1ad0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULLUULU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUUUULLUULUU row1_ULUUUULLUUUULLUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULLUULL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c626e63132c63116313188b0c61633188b630b1818c4584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULLUUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUUUULLUULU row1_ULUUUULLUUUULLUULL

end HeunSpectralTrees.Finite.High.Generated
