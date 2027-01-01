module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUULUUUUU : Verified 1 ⟨⟨1102864583,1111979166⟩,⟨117187500,125000000⟩,⟨937500000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c7363990c63631963181b898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUULUUUUL : Verified 1 ⟨⟨1102864583,1111979166⟩,⟨117187500,125000000⟩,⟨937500000,1000000000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c6e32c6363190e36319631b18c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUULUUUU : Verified 1 ⟨⟨1102864583,1111979166⟩,⟨117187500,125000000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUUUUULUULUUUUU row1_ULUUUULLUUUUULUULUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUULUUUL : Verified 1 ⟨⟨1093750000,1102864583⟩,⟨117187500,125000000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e610c617b8c84e6171b188871b8cb18d8c6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUULUUU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨117187500,125000000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUUUUULUULUUUU row1_ULUUUULLUUUUULUULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUULUULU : Verified 1 ⟨⟨1102864583,1111979166⟩,⟨117187500,125000000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e37110f7171b18c84e371631b1888631b188b18d8c6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUULUULL : Verified 1 ⟨⟨1093750000,1102864583⟩,⟨117187500,125000000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ac610c6163084c616308630bdc426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUULUUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨117187500,125000000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUUUUULUULUULU row1_ULUUUULLUUUUULUULUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUULUU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨117187500,125000000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUUUUULUULUUU row1_ULUUUULLUUUUULUULUUL

end HeunSpectralTrees.Finite.High.Generated
