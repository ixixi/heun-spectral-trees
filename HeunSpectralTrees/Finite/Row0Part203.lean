module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULUULUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨281250000,312500000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c616c6070363194c6070363196343181b1818ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULUULUULU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨250000000,281250000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce20e7106c6863432e2631071318836b835c194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULUULUULL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨250000000,281250000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18d0c686c6063032d706b83634318194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULUULUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,281250000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULUUULUULUULU row0_ULUUULUUULUULUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULUULUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,312500000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULUUULUULUUU row0_ULUUULUUULUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULUULULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨281250000,312500000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ad6c6162b0c6162b7030b18584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULUULULL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,281250000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c6c632c626313713190c606303703196b435a1b1818c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULUULUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,312500000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULUUULUULULU row0_ULUUULUUULUULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULUULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULUUULUULUU row0_ULUUULUUULUULUL

end HeunSpectralTrees.Finite.High.Generated
