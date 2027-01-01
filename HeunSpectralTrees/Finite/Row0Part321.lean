module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUULLUUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨62500000,93750000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e07014c7016303180a0c6170380a70380b1818c0502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUULLUUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨62500000,93750000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c684c606b422c61630a63435a110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUULLUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨62500000,93750000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULULUULLUULLUUU row0_ULULUULLUULLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUULLUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨62500000,93750000⟩,⟨500000000,625000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac614c6170b184a0c630a6b185063031858c2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUULLU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨62500000,93750000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUULLUULLUU row0_ULULUULLUULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUULLLU : Verified 0 ⟨⟨975000000,1012500000⟩,⟨62500000,93750000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c604c7022c63026318110c5630a630b18506b18531858c2816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUULLLL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨62500000,93750000⟩,⟨500000000,625000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18d4d630a0c63026318116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUULLL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨62500000,93750000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUULLUULLLU row0_ULULUULLUULLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULLUULL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨62500000,93750000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULULUULLUULLU row0_ULULUULLUULLL

end HeunSpectralTrees.Finite.High.Generated
