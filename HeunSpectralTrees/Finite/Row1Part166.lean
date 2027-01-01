module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULLLUUU : Verified 1 ⟨⟨1102864583,1111979166⟩,⟨132812500,140625000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac610c6163084c616308630b8dc426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULLLUUL : Verified 1 ⟨⟨1102864583,1111979166⟩,⟨125000000,132812500⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac610c6163084c6171388730b18dc6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULLLUU : Verified 1 ⟨⟨1102864583,1111979166⟩,⟨125000000,140625000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUUULLLULLLUUU row1_ULUUUULUUUULLLULLLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULLLUL : Verified 1 ⟨⟨1093750000,1102864583⟩,⟨125000000,140625000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d684d630862b18426c686b426b4358c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULLLU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨125000000,140625000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULLLULLLUU row1_ULUUUULUUUULLLULLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULLLLU : Verified 1 ⟨⟨1102864583,1111979166⟩,⟨125000000,140625000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d63084d6308630b18426c686b426b14358c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULLLLL : Verified 1 ⟨⟨1093750000,1102864583⟩,⟨125000000,140625000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c684c686b426e0630363031a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULLLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨125000000,140625000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULLLULLLLU row1_ULUUUULUUUULLLULLLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULLLULLLU row1_ULUUUULUUUULLLULLLL

end HeunSpectralTrees.Finite.High.Generated
