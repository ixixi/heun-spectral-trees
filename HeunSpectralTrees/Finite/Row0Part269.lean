module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULLUUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨218750000,250000000⟩,⟨625000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c616c6363190c63631963189b1c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULLUUUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,218750000⟩,⟨625000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c71363990c703631963181b18c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULLUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLUULLUUUUU row0_ULUUULLUULLUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULLUUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e27190c63719631b18c84c6363586b5b1858c2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULLUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLUULLUUUU row0_ULUUULLUULLUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULLUULU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ef2c637190c636319631b18c84c636b1586b15b1858c2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULLUULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ac610c6173084c6871b18c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULLUUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLUULLUULU row0_ULUUULLUULLUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULLUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLUULLUUU row0_ULUUULLUULLUUL

end HeunSpectralTrees.Finite.High.Generated
