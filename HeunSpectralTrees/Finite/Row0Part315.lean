module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUUUUULUU : Verified 0 ⟨⟨1031250000,1050000000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2e790f7971b8c84c686b436b4358c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUUUUULUL : Verified 0 ⟨⟨1012500000,1031250000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c710e7173c84c606b4363435a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUUUUULU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULULUULLUUUUULUU row0_ULULUULLUUUUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUUUUULL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac610c6163084c7036303181a2c616308630b1c42703181b181ad0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUUUUUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUULLUUUUULU row0_ULULUULLUUUUULL

end HeunSpectralTrees.Finite.High.Generated
