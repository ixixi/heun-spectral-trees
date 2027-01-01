module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLULUUUUU : Verified 0 ⟨⟨937500000,975000000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610c6163084d718631b18c22c616308738b9c42631b18c318d8d6110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLULUUUUL : Verified 0 ⟨⟨937500000,975000000⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0d684f631a2c686b1842631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLULUUUU : Verified 0 ⟨⟨937500000,975000000⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUULLULUUUUU row0_ULULUULLULUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLULUUULU : Verified 0 ⟨⟨937500000,975000000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c6363184c6363181a2c61718631b18c26381b1818c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLULUUULL : Verified 0 ⟨⟨937500000,975000000⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c0c604c631a2c606b4271b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLULUUUL : Verified 0 ⟨⟨937500000,975000000⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUULLULUUULU row0_ULULUULLULUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLULUUU : Verified 0 ⟨⟨937500000,975000000⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULULUULLULUUUU row0_ULULUULLULUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLULUULUU : Verified 0 ⟨⟨918750000,937500000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c617184c63631a2d628630b18426b43d8c6116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLULUULUL : Verified 0 ⟨⟨900000000,918750000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0d684c63631a2d6862b184263035a116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLULUULU : Verified 0 ⟨⟨900000000,937500000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULULUULLULUULUU row0_ULULUULLULUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLULUULL : Verified 0 ⟨⟨900000000,937500000⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6302638d10c63026311631a1318c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLULUUL : Verified 0 ⟨⟨900000000,937500000⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUULLULUULU row0_ULULUULLULUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLULUU : Verified 0 ⟨⟨900000000,975000000⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULULUULLULUUU row0_ULULUULLULUUL

end HeunSpectralTrees.Finite.High.Generated
