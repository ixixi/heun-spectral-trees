module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 1) (bits := 0x1)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULULUUU : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1cc6268c62630b18537131c4982e26313462318131858c29b18988c44c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULULUUL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c68c46313832e34623189c194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULULUU : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULLULULULUUU row0_ULUUUULLULULULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULULULU : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨78125000,93750000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ef48c6263137b8d02e713463131858c09b98c4c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULULULL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨78125000,93750000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c716e3110e24623898194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULULUL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨78125000,93750000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULLULULULULU row0_ULUUUULLULULULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULULU : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨78125000,93750000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULLULULULUU row0_ULUUUULLULULULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULULL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨62500000,78125000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 1) (bits := 0x1)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULUL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULLULULULU row0_ULUUUULLULULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULLULULUU row0_ULUUUULLULULUL

end HeunSpectralTrees.Finite.High.Generated
