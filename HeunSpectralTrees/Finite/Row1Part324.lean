module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLLUUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨101562500,109375000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c2c710c61638c84f7196b18c871b18cbd8c6426f98c4d0a10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLLUUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨101562500,109375000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c2e10c617084c616388638b1c6426f9cd0a10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLLUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨101562500,109375000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUUUUULLLUUUU row1_ULUUUULLUUUUULLLUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLLUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨93750000,101562500⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1e39b9cd1428)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLLUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULLUUUUULLLUUU row1_ULUUUULLUUUUULLLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLLUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1eb428c6063026b435c21379cd082f9a1463031a135c21c2e109bce268414)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULLLU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUUUUULLLUU row1_ULUUUULLUUUUULLLUL

end HeunSpectralTrees.Finite.High.Generated
