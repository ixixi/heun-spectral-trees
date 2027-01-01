module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULULUUULUU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c2c616e638638163030b4c7063017030b631b1883d8e0b5c18c05a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULUUULULU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4c620e7102e71063416c631a7b18d063531e81635318a83898c40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULUUULULL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ae20c602c687016c626350713188171318835c40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULUUULUL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULULULUUULULU row0_ULULULUUULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULUUULU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULULULUUULUU row0_ULULULUUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULUUULL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c56b0c61630b630380b818584c7638630b1b1858ac22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULUUUL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULULULUUULU row0_ULULULUUULL

end HeunSpectralTrees.Finite.High.Generated
