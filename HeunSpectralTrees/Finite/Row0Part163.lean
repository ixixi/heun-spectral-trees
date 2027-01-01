module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLUUUUUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,187500000⟩,⟨687500000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6c632c63190c6363197318c84f79631bca631bcb18d8c6502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLUUUUUL : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,187500000⟩,⟨687500000,750000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ef2c730f7196318984f617bca7bcb8de502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLUUUUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,187500000⟩,⟨687500000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULULULLUUUUUU row0_ULUUUULULULLUUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLUUUULU : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,187500000⟩,⟨687500000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec2e3794e379631b8ca0c616308630bd8422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLUUUULL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,187500000⟩,⟨687500000,750000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c614c617bca0c61630a630b18502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLUUUUL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,187500000⟩,⟨687500000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULULULLUUUULU row0_ULUUUULULULLUUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULULLUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨156250000,187500000⟩,⟨687500000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULULULLUUUUU row0_ULUUUULULULLUUUUL

end HeunSpectralTrees.Finite.High.Generated
