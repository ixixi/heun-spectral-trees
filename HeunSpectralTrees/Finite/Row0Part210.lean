module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUULUUU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c707014c606173883180a0c63026318d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUULUULU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0e02e0616e710638363838194c686362b143185a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUULUULL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc70c632c6373186303194c60636b43181a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUULUUL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULUULUULU row0_ULUUULUULUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUULUU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULUULUUU row0_ULUUULUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUULUL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ac630c602c6063639630b81b18c84e0703142738816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUULU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULUULUU row0_ULUUULUULUL

end HeunSpectralTrees.Finite.High.Generated
