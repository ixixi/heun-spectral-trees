module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUUULULU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨312500000,375000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c70c7713184)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUUULULL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨250000000,312500000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c74f2c77031a73190c63630381a713196314381b158a18c50d31c09c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUUULUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUUUULULU row0_ULUUUUUULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUUULLUU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ec5634c5637031bca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUUULLULU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c684c7026c62632d62a62b150631318a83738831a194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUUULLULL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ae20c606c632c626350738836343194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUUULLUL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUUUULLULU row0_ULUUUUUULLULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUUULLU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUUUULLUU row0_ULUUUUUULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUUULLL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ec7610e06361631389b1c84c63c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUUULL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUUUULLU row0_ULUUUUUULLL

end HeunSpectralTrees.Finite.High.Generated
