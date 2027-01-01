module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUUUULUUU : Verified 0 ⟨⟨993750000,1012500000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2e3790e3719631b8c84d6b6b586b5b58ac22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUUUULUUL : Verified 0 ⟨⟨975000000,993750000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e710f7971bc84c6363586b5b5ac22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUUUULUU : Verified 0 ⟨⟨975000000,1012500000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULULUULLUUUULUUU row0_ULULUULLUUUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUUUULUL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c6163084c6371b18c22c616308630b9c426381b18d8d6110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUUUULU : Verified 0 ⟨⟨975000000,1012500000⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUULLUUUULUU row0_ULULUULLUUUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUUUULLU : Verified 0 ⟨⟨975000000,1012500000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c630c6b63084c63036303181a2c636308638b9c426303181b181ad0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUUUULLL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d684c63631a2d68630b18c2631b18c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUUUULL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUULLUUUULLU row0_ULULUULLUUUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUUUUL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULULUULLUUUULU row0_ULULUULLUUUULL

end HeunSpectralTrees.Finite.High.Generated
