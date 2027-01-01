module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLUULUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨281250000,312500000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ec2c7610c761631bc84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLUULUUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,281250000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0e06c632c686343703190c68630363196b8835c1b181c0c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLUULUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,312500000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUUULLUULUUUU row0_ULUUUUULLUULUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLUULUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,312500000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c2c636390c63639631389b18c84d62862bd8422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLUULUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUUULLUULUUU row0_ULUUUUULLUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLUULULU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨250000000,312500000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c2c636394c636397031b18ca0c562862bd8422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLUULULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨250000000,312500000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac610c61631b084c60631422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLUULUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUUULLUULULU row0_ULUUUUULLUULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLUULU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUUULLUULUU row0_ULUUUUULLUULUL

end HeunSpectralTrees.Finite.High.Generated
