module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULLULUUU : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2ea0c686ea6385063032c6870b18426b18836b18d31dac6835c4190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULLULUUL : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ec632d6b631b18590)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULLULUU : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row0_UUULLULUUU row0_UUULLULUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULLULULUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c6c636b584c63635b858c2c22c6863cbde426381b5ad8c2e16116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULLULULUL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e363184c631b18c22e31a718506318d318c6816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULLULULU : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row0_UUULLULULUU row0_UUULLULULUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULLULULL : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18e06b8434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULLULUL : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row0_UUULLULULU row0_UUULLULULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULLULU : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row0_UUULLULUU row0_UUULLULUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULLULLUUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2d6f7963b1c84c616b18426b1a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULLULLUUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d6c616308630b18434c630b1e427031858f2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULLULLUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row0_UUULLULLUUU row0_UUULLULLUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULLULLUL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c636b584c6b42635a132c63630b1842631a135a196)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULLULLU : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row0_UUULLULLUU row0_UUULLULLUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULLULLL : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1e07014c63187b18c16)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULLULL : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row0_UUULLULLU row0_UUULLULLL

set_option maxHeartbeats 20000000 in
theorem row0_UUULLUL : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row0_UUULLULU row0_UUULLULL

end HeunSpectralTrees.Finite.High.Generated
