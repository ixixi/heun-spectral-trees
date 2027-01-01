module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULUULUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,187500000⟩,⟨812500000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2c610c62631173886e71638871388b9c432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULUULUUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,187500000⟩,⟨750000000,812500000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2e716c61738b0c6263106b535a832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULUULUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLUUUULUULUUU row1_ULUUULLUUUULUULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULUULULU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,187500000⟩,⟨812500000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2c6263116e716313188b0d6a7388631388b1898c4432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULUULULL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,187500000⟩,⟨750000000,812500000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4e2716e7171388b0c6263506b535a832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULUULUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLUUUULUULULU row1_ULUUULLUUUULUULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULUULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLUUUULUULUU row1_ULUUULLUUUULUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULUULLU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c61686d60630b8434d6071318436b431858c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULUULLL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c6263106d6871318832d68630b18436b431898c4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULUULL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLUUUULUULLU row1_ULUUULLUUUULUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULLUUUULUULU row1_ULUUULLUUUULUULL

end HeunSpectralTrees.Finite.High.Generated
