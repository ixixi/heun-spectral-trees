module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULLLUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c631370318110c7370b81163189b1898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULLLUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ce2c6263110c626311631318c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULLLU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLULUUULLLUU row1_ULUUUULLULUUULLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULLLL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c710c6173884e71631318886313188b1898c4426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUULLL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLULUUULLLU row1_ULUUUULLULUUULLLL

end HeunSpectralTrees.Finite.High.Generated
