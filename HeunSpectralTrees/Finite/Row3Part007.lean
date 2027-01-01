module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUULLUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac6c616b0d6363b1c84d626b630b1b5d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUULLULUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c72c7014c626313196303180a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUULLULUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4c6c62732e0636303194c626313703813189963b98c39c18c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUULLULU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row3_UUULLUULLULUU row3_UUULLUULLULUL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUULLULLU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨500000000,625000000⟩,⟨625000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d702c616e63063318816303180b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUULLULLL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨500000000,625000000⟩,⟨500000000,625000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c616e0702630318116313188b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUULLULL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row3_UUULLUULLULLU row3_UUULLUULLULLL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUULLUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row3_UUULLUULLULU row3_UUULLUULLULL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUULLU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row3_UUULLUULLUU row3_UUULLUULLUL

end HeunSpectralTrees.Finite.High.Generated
