module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLUUULU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,187500000⟩,⟨625000000,687500000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2e30c6163184c616308630bd8422e6163187bcb5c4c2630bd843d85ef2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLUUULL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,187500000⟩,⟨625000000,687500000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac610c6163084c56308630bd8426d686b18426b143158c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLUUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨156250000,187500000⟩,⟨625000000,687500000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULULULLUUULU row0_ULUUUULULULLUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLUULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,156250000⟩,⟨687500000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1e7328c61718630b8c2638cbe43d8c65e32132f98c4ca10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLUULL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,156250000⟩,⟨625000000,687500000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ce68e16870bc2630b8c31858c6132f9cca10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULULULLUULU row0_ULUUUULULULLUULL

end HeunSpectralTrees.Finite.High.Generated
