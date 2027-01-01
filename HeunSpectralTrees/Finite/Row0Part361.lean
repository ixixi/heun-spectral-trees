module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLUUULUUU : Verified 0 ⟨⟨862500000,900000000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac614c61630a0c70263116318131c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLUUULUUL : Verified 0 ⟨⟨862500000,900000000⟩,⟨62500000,93750000⟩,⟨875000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e22c6302638116c62631163181318c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLUUULUU : Verified 0 ⟨⟨862500000,900000000⟩,⟨62500000,125000000⟩,⟨875000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULLUULLUUULUUU row0_ULLUULLUUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLUUULUL : Verified 0 ⟨⟨862500000,900000000⟩,⟨62500000,125000000⟩,⟨750000000,875000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e27116c6a71388b0e26310635358c2832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLUUULU : Verified 0 ⟨⟨862500000,900000000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULLUULLUUULUU row0_ULLUULLUUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLUUULL : Verified 0 ⟨⟨825000000,862500000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c616c5630b0c686b8832c6171388b7138b1898c4587131a839c5c4e22194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLUUUL : Verified 0 ⟨⟨825000000,900000000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULLUULLUUULU row0_ULLUULLUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLUULU : Verified 0 ⟨⟨825000000,900000000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2f2c617bc8703a194d6308631971318cb1e98f44358c218ac610ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLUULL : Verified 0 ⟨⟨825000000,900000000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2d718638194c60719635b1c683181ac50ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLUUL : Verified 0 ⟨⟨825000000,900000000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULLUULLUULU row0_ULLUULLUULL

end HeunSpectralTrees.Finite.High.Generated
