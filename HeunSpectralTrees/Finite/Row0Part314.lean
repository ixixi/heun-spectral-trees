module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUUUUUUUU : Verified 0 ⟨⟨1031250000,1050000000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c6363190c636319639b1cc84c63719631b18c8630b1843185ac21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUUUUUUUL : Verified 0 ⟨⟨1012500000,1031250000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6e32c637190c636319631b18c84d6b71bc8631b8cb18d8c6422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUUUUUUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULULUULLUUUUUUUU row0_ULULUULLUUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUUUUUULU : Verified 0 ⟨⟨1031250000,1050000000⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2e710e2719631b8c84c6b73887bcb8dc6422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUUUUUULL : Verified 0 ⟨⟨1012500000,1031250000⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c610e717bc84c6363186b5b5ac22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUUUUUUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULULUULLUUUUUULU row0_ULULUULLUUUUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUUUUUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUULLUUUUUUU row0_ULULUULLUUUUUUL

end HeunSpectralTrees.Finite.High.Generated
