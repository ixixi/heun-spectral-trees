module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUUULUUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ac62610c6261638138884d62a62b1898506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUUULUULUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18ac50c5713084c7022c761631b0a631b0b818d8e50634358a114)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUUULUULUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c6284c622c562862b1d842638114)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUUULUULU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUUUULUULUU row0_ULUUUUUULUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUUULUULLUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,312500000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6f2e06363194c6070363196343181b18ca0c562862b1d8422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUUULUULLUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,312500000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac63610c6361631bc84c60631422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUUULUULLU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUUUULUULLUU row0_ULUUUUUULUULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUUULUULLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac50c56284c7022c563b0a63b0b18d850630318a114)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUUULUULL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUUUULUULLU row0_ULUUUUUULUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUUULUUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUUUULUULU row0_ULUUUUUULUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUUULUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUUUULUUU row0_ULUUUUUULUUL

end HeunSpectralTrees.Finite.High.Generated
