module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULUU : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18ec5634e07630b1a0e70632c571308630363030b81b189858ac270318138990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULUL : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6384c602e06361638831b80a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULU : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUUULUU row0_ULUUUUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLUUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨312500000,375000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ec630c6362b184c6063c22c686b1c263116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLUUUUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨312500000,375000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac74c7631a0e27102e0630263016)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLUUUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨312500000,375000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUUULLUUUUU row0_ULUUUUULLUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLUUUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨312500000,375000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c604c622c62616c787b1c26381163181388b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLUUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUUULLUUUU row0_ULUUUUULLUUUL

end HeunSpectralTrees.Finite.High.Generated
