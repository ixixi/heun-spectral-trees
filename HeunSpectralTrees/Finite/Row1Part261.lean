module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULULLLLUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,140625000⟩,⟨687500000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e06c6063434c6370381a2c686b436b4358c21a7031a1b1a1ad0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULULLLLUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,140625000⟩,⟨625000000,687500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634e3631a2c7037031a1a631b1c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULULLLLU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,140625000⟩,⟨625000000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULULUULULLLLUU row1_ULUUUULULUULULLLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULULLLLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨125000000,140625000⟩,⟨625000000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622f631a63d10e3631a7b8d1631b18d318d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULULLLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,140625000⟩,⟨625000000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULUULULLLLU row1_ULUUUULULUULULLLLL

end HeunSpectralTrees.Finite.High.Generated
