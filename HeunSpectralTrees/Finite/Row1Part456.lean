module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULUULULUUUU : Verified 1 ⟨⟨1002604166,1020833333⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac50d63086c616308630b98434c6863436b14358a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULUULULUUUL : Verified 1 ⟨⟨984374999,1002604166⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0c686d6286b1434e07036303181a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULUULULUUU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULULUULULUUUU row1_ULUULULUULULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULUULULUUL : Verified 1 ⟨⟨984374999,1020833333⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6e07034f631a2e070363435a1a631b81c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULUULULUU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUULULUULULUUU row1_ULUULULUULULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULUULULULUU : Verified 1 ⟨⟨1002604166,1020833333⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d6286d630862b18434c606b42634358a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULUULULULUL : Verified 1 ⟨⟨984374999,1002604166⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c0c606c686b434c7036303181a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULUULULULU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULULUULULULUU row1_ULUULULUULULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULUULULULL : Verified 1 ⟨⟨984374999,1020833333⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac614c61630380a0c7027117031a131c0886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULUULULUL : Verified 1 ⟨⟨984374999,1020833333⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUULULUULULULU row1_ULUULULUULULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULUULULU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUULULUULULUU row1_ULUULULUULULUL

end HeunSpectralTrees.Finite.High.Generated
