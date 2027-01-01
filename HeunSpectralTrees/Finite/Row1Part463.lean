module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUULUUUUUU : Verified 1 ⟨⟨1002604166,1020833333⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c7363990c713638996b189b98c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUULUUUUUL : Verified 1 ⟨⟨984374999,1002604166⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c6e32c6363190c636319631b18c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUULUUUUU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULULLUULUUUUUU row1_ULUULULLUULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUULUUUUL : Verified 1 ⟨⟨984374999,1020833333⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e2e790e797b8c84f7971b8c871b8cb8dc6420)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUULUUUU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUULULLUULUUUUU row1_ULUULULLUULUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUULUUULU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨78125000,93750000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2d710e7171b8c84f7971b8c871b18cb18d8c6420)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUULUUULL : Verified 1 ⟨⟨984374999,1020833333⟩,⟨78125000,93750000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ac610c6163084c616388638b9e420)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUULUUUL : Verified 1 ⟨⟨984374999,1020833333⟩,⟨78125000,93750000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUULULLUULUUULU row1_ULUULULLUULUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUULUUU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨78125000,93750000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUULULLUULUUUU row1_ULUULULLUULUUUL

end HeunSpectralTrees.Finite.High.Generated
