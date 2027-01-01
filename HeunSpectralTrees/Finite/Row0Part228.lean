module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULULUUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨375000000,500000000⟩,⟨625000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c614c6263016e061630380a630b818530c6163506b4363435a13158c2982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULULUUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨375000000,500000000⟩,⟨500000000,625000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4c626d630a631530e26b6315318982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULULUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULULULUUU row0_ULUUULULULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULULULUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨375000000,500000000⟩,⟨625000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610c617bc84e0701630bd8426d6308630bde426b431858c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULULULUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨375000000,500000000⟩,⟨625000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c6163084c686b18426c630a6b185063535a832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULULULU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨375000000,500000000⟩,⟨625000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULULULULUU row0_ULUUULULULULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULULULL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨375000000,500000000⟩,⟨500000000,625000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e04c630a6c70263132c616b4262b18536b1a1318d0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULULUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULULULULU row0_ULUUULULULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULULU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULULULUU row0_ULUUULULULUL

end HeunSpectralTrees.Finite.High.Generated
