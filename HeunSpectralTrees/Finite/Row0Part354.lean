module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULLULLU : Verified 0 ⟨⟨900000000,975000000⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18f2e363587038194f630bde426318d16)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULLULLL : Verified 0 ⟨⟨900000000,975000000⟩,⟨0,125000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18e10c635970b818e02c84c630b81e42630b5858c614c632132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULLULL : Verified 0 ⟨⟨900000000,975000000⟩,⟨0,250000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULULLULLU row0_ULULLULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULULLL : Verified 0 ⟨⟨900000000,1050000000⟩,⟨0,500000000⟩,⟨0,250000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1d638c84c708631432c6380a70380b62b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUUUUU : Verified 0 ⟨⟨750000000,900000000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e04c6e062b89427130)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUUUULU : Verified 0 ⟨⟨825000000,900000000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1ae20e02e056d630a630b18dc05071318e8171318a8380b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUUUULL : Verified 0 ⟨⟨750000000,825000000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c6d63107017030b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUUUUL : Verified 0 ⟨⟨750000000,900000000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULLUUUULU row0_ULLUUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUUUU : Verified 0 ⟨⟨750000000,900000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULLUUUUU row0_ULLUUUUL

end HeunSpectralTrees.Finite.High.Generated
