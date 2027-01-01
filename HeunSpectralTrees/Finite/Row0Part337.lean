module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULUULLU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0d6284f63422c617bca630b8de507b18c318d8d6114)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULUULLL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c604c71a2d630a62b185063d358c6814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULUULL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULULULULUULLU row0_ULULULULUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULULUUUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e14d630a0c71a7b8d02c61630a630b185062b18d318d8c2816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULULUUUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c4c620e263102c62635063131a816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULULUUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULULULULULUUUU row0_ULULULULULUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULULUUL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4e20e7102e263107138816c62635063131e8163185358c2831a98c6340b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULULULUU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row0_ULULULULULUUU row0_ULULULULULUUL

end HeunSpectralTrees.Finite.High.Generated
