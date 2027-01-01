module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUULUUUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨171875000,187500000⟩,⟨812500000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e06e063034c63631a2c6063026381163031a13818c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUULUUUL : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨171875000,187500000⟩,⟨750000000,812500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c6363194c63703181a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUULUUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨171875000,187500000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUULLUULUUUU row0_ULUUUULUUULLUULUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUULUUL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨171875000,187500000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec2f794e379631b8ca0c63631a7b18d1631b18d318d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUULUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨171875000,187500000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUULLUULUUU row0_ULUUUULUUULLUULUUL

end HeunSpectralTrees.Finite.High.Generated
