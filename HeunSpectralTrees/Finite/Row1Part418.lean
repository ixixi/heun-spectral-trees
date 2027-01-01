module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUULUULUU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6e32c6363194c6363196381b18ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUULUULUL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c6363194c63036381963181b18c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUULUULU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULLUUULUULUU row1_ULUUULLUUULUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUULUULL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c6e32c6363194c6363196381b18ca0c6b71bca71bcb18d8c6502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUULUUL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLUUULUULU row1_ULUUULLUUULUULL

end HeunSpectralTrees.Finite.High.Generated
