module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULUUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨218750000,250000000⟩,⟨625000000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632f631a63190c62631363196313189b1898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULUUUULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,218750000⟩,⟨687500000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d7184c63631a2e36318631b18c2631b81c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULUUUULL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,218750000⟩,⟨625000000,687500000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c684f631a2d686b8c2631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULUUUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,218750000⟩,⟨625000000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLUUULUUUULU row0_ULUUULLUUULUUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLUUULUUUUU row0_ULUUULLUUULUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULUUULU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨218750000,250000000⟩,⟨625000000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ec2c63790c6379631b18c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULUUULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,218750000⟩,⟨625000000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c631a63110c702631963031a1389c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULUUUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLUUULUUULU row0_ULUUULLUUULUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULUUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLUUULUUUU row0_ULUUULLUUULUUUL

end HeunSpectralTrees.Finite.High.Generated
