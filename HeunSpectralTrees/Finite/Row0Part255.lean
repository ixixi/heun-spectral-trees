module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULLLLUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨125000000,156250000⟩,⟨812500000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc0c6163582e371a63106313188b1898c4416)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULLLLUL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨125000000,156250000⟩,⟨750000000,812500000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc0c6163082d7a71071388b1898c4416)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULLLLU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLUUUULLLLUU row0_ULUUULLUUUULLLLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULLLLLU : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨125000000,156250000⟩,⟨812500000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610e71738886c616308738b89c4432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULLLLLL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨125000000,156250000⟩,⟨750000000,812500000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c2c610e7173886c626310738b9c432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULLLLL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLUUUULLLLLU row0_ULUUULLUUUULLLLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULLLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLUUUULLLLU row0_ULUUULLUUUULLLLL

end HeunSpectralTrees.Finite.High.Generated
