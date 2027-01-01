module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUUUUUUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨218750000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ae20c686c62713635318984)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUUUUUUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨187500000,218750000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6d634c6362b5a0c56b631b1ca631bcb18d8c6504)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUUUUUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULULUULUUUUUUU row0_ULULUULUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUUUUUL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac74f631a0c60632c6a730b6b1b15ad0731b89ac14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUUUUU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULULUULUUUUUU row0_ULULUULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUUUULUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c614c5630a6c617030a630b818530d62a62b1850635358a832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUUUULUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6d6b4d6b62b15a0e263107138832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUUUULU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUULUUUULUU row0_ULULUULUUUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUUUULL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4e26c6263130d71063432d62a6315362b185358a9863131a83898c4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUUUUL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULULUULUUUULU row0_ULULUULUUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUUUU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULULUULUUUUU row0_ULULUULUUUUL

end HeunSpectralTrees.Finite.High.Generated
