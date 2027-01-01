module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLUULU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c6d687034c634263132c60636b143181a63035a1318990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLUULLUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨500000000,625000000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c61630b0c61630b630b18582c6173c86b1b858c16)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLUULLUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨500000000,625000000⟩,⟨750000000,875000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c6c630c6363182d686b18416)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLUULLU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row0_UUULULLLUULLUU row0_UUULULLLUULLUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLUULLLU : Verified 0 ⟨⟨975000000,1012500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c6163084c68631b58c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLUULLLL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ec630c763182c763963b18c8630b85b1858c2c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLUULLL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row0_UUULULLLUULLLU row0_UUULULLLUULLLL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLUULL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row0_UUULULLLUULLU row0_UUULULLLUULLL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLUUL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row0_UUULULLLUULU row0_UUULULLLUULL

end HeunSpectralTrees.Finite.High.Generated
