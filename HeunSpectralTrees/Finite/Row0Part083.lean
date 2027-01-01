module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUULLUUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨171875000,187500000⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c606c6063434c6370381a2c686b436b4358a1a6303181b1818d0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUULLUUL : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨171875000,187500000⟩,⟨750000000,812500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c7034c63631a2e07036303181a631b1c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUULLUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨171875000,187500000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUULUULLUUU row0_ULUUUULUUUULUULLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUULLUL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨171875000,187500000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ec2c63794c63631a7b18d10c63631a7b18d1631b81c0d318d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUULLU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨171875000,187500000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUULUULLUU row0_ULUUUULUUUULUULLUL

end HeunSpectralTrees.Finite.High.Generated
