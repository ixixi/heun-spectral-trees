module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULUUUUUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,187500000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c632e271363194f6319631b1818c0ca0c761631bca631bcb18d8c6502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULUUUUUL : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,187500000⟩,⟨687500000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c632e63190c7363197b188c84e379631bca631bcb18d8c6502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULUUUUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,187500000⟩,⟨687500000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULULUULUUUUUU row0_ULUUUULULUULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULUUUULU : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨171875000,187500000⟩,⟨687500000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2f610c617b084c56308630bd8426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULUUUULL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,171875000⟩,⟨687500000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec2c63794c63719631b18ca0c63631a63d1631b18d318d8c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULUUUUL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,187500000⟩,⟨687500000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULULUULUUUULU row0_ULUUUULULUULUUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨156250000,187500000⟩,⟨687500000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULULUULUUUUU row0_ULUUUULULUULUUUUL

end HeunSpectralTrees.Finite.High.Generated
