module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLUULLUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨281250000,312500000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6f2c636390c63639630381b18c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLUULLUULU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨250000000,281250000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ae0d706c6063032e263107318836b431a194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLUULLUULL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨250000000,281250000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18d0c606e0632d70634363038194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLUULLUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,281250000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUUULLUULLUULU row0_ULUUUUULLUULLUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLUULLUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,312500000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUUULLUULLUUU row0_ULUUUUULLUULLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLUULLUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,312500000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c72e271363190e070363196343189b898c84c6163b0863b0b18de422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLUULLU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUUULLUULLUU row0_ULUUUUULLUULLUL

end HeunSpectralTrees.Finite.High.Generated
