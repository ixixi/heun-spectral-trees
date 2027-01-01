module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULLUUUUU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨78125000,93750000⟩,⟨937500000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c61630a6c62630b18530c62630b185370b8531858c2982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULLUUUUL : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨78125000,93750000⟩,⟨875000000,937500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4d630a6c6270b18532c6270b185363131858c2990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULLUUUU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULLULULLUUUUU row0_ULUUUULLULULLUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULLUUULU : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨78125000,93750000⟩,⟨937500000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c70a6c62630b18530c6263185363131858c2982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULLUUULL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨78125000,93750000⟩,⟨875000000,937500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4c626c6263530c62631363131a982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULLUUUL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULLULULLUUULU row0_ULUUUULLULULLUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULLUUU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULLULULLUUUU row0_ULUUUULLULULLUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULLUULU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e6c63132c736318990c7136318996389b18c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULLUULL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e6c732c7363990c73638996389b18c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULLUUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULLULULLUULU row0_ULUUUULLULULLUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULULLUU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULLULULLUUU row0_ULUUUULLULULLUUL

end HeunSpectralTrees.Finite.High.Generated
