module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUUUUUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨218750000,250000000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c2e7107014)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUUUUUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,218750000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c614c5630a0e263102e06162b181a631b0b18d8e5063813189c4c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUUUUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULULUUUUUUU row1_ULUUUULULUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUUUUULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨218750000,250000000⟩,⟨625000000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18e0c2e2631063014)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUUUUULLU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,218750000⟩,⟨687500000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c604e0630a6c61630a62b18530c76302631318982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUUUUULLL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,218750000⟩,⟨625000000,687500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c0c684c61631a0c62631d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUUUUULL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,218750000⟩,⟨625000000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULULUUUUULLU row1_ULUUUULULUUUUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUUUUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULULUUUUULU row1_ULUUUULULUUUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUUUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULULUUUUUU row1_ULUUUULULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUUUULU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ac62614c62617131a8388a0e0631422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUUUULL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1cac62614c62617031a13188a0c686b1422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUUUUL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULULUUUULU row1_ULUUUULULUUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUUUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULUUUUU row1_ULUUUULULUUUUL

end HeunSpectralTrees.Finite.High.Generated
