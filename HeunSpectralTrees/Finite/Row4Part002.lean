module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUUULULUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c4c6d63070b2c7703194c68630a63136b4318135a1963031b1a18ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUUULULULUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ad4e16a0e163086c616a630b850631358832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUUULULULUL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2c710e163084d63086b426d6b70b58638bde42630b1e4358c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUUULULULU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 2 row4_UUULLUUULULULUU row4_UUULLUUULULULUL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUUULULULL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18d0c684d63186b18c22e070263431a116c626b106b436b1385a8358c2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUUULULUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 0 row4_UUULLUUULULULU row4_UUULLUUULULULL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUUULULU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row4_UUULLUUULULUU row4_UUULLUUULULUL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUUULULLU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18cc6c62632c76394d62630b630b13189963031b1818ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUUULULLLU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ad0d684c6863026d63086b84263431a132c6163086b436b1358835c2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUUULULLLL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c2e04c626e0630263132d708630363318831a194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUUULULLL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 0 row4_UUULLUUULULLLU row4_UUULLUUULULLLL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUUULULL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row4_UUULLUUULULLU row4_UUULLUUULULLL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUUULUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row4_UUULLUUULULU row4_UUULLUUULULL

end HeunSpectralTrees.Finite.High.Generated
