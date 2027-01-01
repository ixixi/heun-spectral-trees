module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULULLLUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨125000000,140625000⟩,⟨687500000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c632c63194f178ca0e634171b5a0a78cb8c6506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULULLLUL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨125000000,140625000⟩,⟨625000000,687500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2e10c617084c617086318cb8426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULULLLU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨125000000,140625000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULULUULULLLUU row0_ULUUUULULUULULLLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULULLLLU : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨125000000,140625000⟩,⟨687500000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c56302638d10c6302635163031a138d8c0886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULULLLLL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨125000000,140625000⟩,⟨625000000,687500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e22c6263110c627116315318886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULULLLL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨125000000,140625000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULULUULULLLLU row0_ULUUUULULUULULLLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULULLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,140625000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULULUULULLLU row0_ULUUUULULUULULLLL

end HeunSpectralTrees.Finite.High.Generated
