module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUUULUU : Verified 1 ⟨⟨1102864583,1111979166⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c610c617b884c617308730b18de426d62862b18426b1843158c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUUULUL : Verified 1 ⟨⟨1093750000,1102864583⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d6284d686b18426c60634263431a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUUULU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULLLUUULUU row1_ULUUUULUUUULLLUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUUULL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c606c6863434c6370381a2d686b1436b1843158c21a63435a131a1ad0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUUUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULLLUUULU row1_ULUUUULUUUULLLUUULL

end HeunSpectralTrees.Finite.High.Generated
