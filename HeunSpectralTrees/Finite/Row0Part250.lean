module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULUULUUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,187500000⟩,⟨812500000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad4d70a6c63639a0f7a7bd1738b1898c4582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULUULUUL : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,187500000⟩,⟨750000000,812500000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c794e371a0c617bca7bcbde502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULUULUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLUUUULUULUUU row0_ULUUULLUUUULUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULUULUL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c6263110c61630a630b18502c626311630b9c58630b1853185ef2814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULUULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLUUUULUULUU row0_ULUUULLUUUULUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULUULLU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ae14c620d63136b18982d606313836b8431858c2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULUULLL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad4d6a0c6b6b8982e716b18586b89b58c4c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULUULL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLUUUULUULLU row0_ULUUULLUUUULUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULLUUUULUULU row0_ULUUULLUUUULUULL

end HeunSpectralTrees.Finite.High.Generated
