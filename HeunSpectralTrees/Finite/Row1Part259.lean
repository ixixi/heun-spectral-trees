module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULULLULUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨125000000,140625000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac50c563086c56308630b98434c686b436b14358c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULULLULUUL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨125000000,140625000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c686c686b1434e070363031a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULULLULUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,140625000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULUULULLULUUU row1_ULUUUULULUULULLULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULULLULUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,140625000⟩,⟨625000000,687500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6e07034c63631a2c606343634358a1a6381b1818d0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULULLULU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,140625000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULULUULULLULUU row1_ULUUUULULUULULLULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULULLULL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨125000000,140625000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18f4c622c63631a7b18d10c63631a7b18d16381b818c0d318d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULULLUL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,140625000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULUULULLULU row1_ULUUUULULUULULLULL

end HeunSpectralTrees.Finite.High.Generated
