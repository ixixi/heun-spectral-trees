module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULLLUUU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d4d630a0ea6b18502c626311631813818c088630bd8538d858c6e32814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULLLUUL : Verified 1 ⟨⟨984374999,1020833333⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2ea0e063432d6a6b185073883898d4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULLLUU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULUULLULLLUUU row1_ULUULLULLLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULLLUL : Verified 1 ⟨⟨947916666,984374999⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0e82c708638116e263507131a81635389c4431a9ac6140b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULLLU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULLULLLUU row1_ULUULLULLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULLLLU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨0,62500000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e02c63014c70b70b5c458638b1c43898c458cc6221a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULLLLL : Verified 1 ⟨⟨947916666,984374999⟩,⟨0,62500000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c63014d7886b1c5b185ce22c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULLLL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨0,62500000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULLULLLLU row1_ULUULLULLLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULLL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨0,125000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULUULLULLLU row1_ULUULLULLLL

end HeunSpectralTrees.Finite.High.Generated
