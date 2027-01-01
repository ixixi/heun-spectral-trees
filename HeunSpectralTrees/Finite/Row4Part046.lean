module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLLLUUUU : Verified 4 ⟨⟨962890625,996093750⟩,⟨93750000,125000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ed2d631a73990e3631a7138996381b1c0d31c09c0e04c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLLLUUUL : Verified 4 ⟨⟨962890625,996093750⟩,⟨62500000,93750000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e32e07027b18d10c6271b81170381318d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLLLUUU : Verified 4 ⟨⟨962890625,996093750⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULLLLUUUU row4_UULUUULLLLUUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLLLUULU : Verified 4 ⟨⟨962890625,996093750⟩,⟨62500000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc622c6263110e717138b6313188b1898c4582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLLLUULL : Verified 4 ⟨⟨962890625,996093750⟩,⟨62500000,125000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d2c62638110c6b630b898582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLLLUUL : Verified 4 ⟨⟨962890625,996093750⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row4_UULUUULLLLUULU row4_UULUUULLLLUULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLLLUU : Verified 4 ⟨⟨962890625,996093750⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row4_UULUUULLLLUUU row4_UULUUULLLLUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLLLUL : Verified 4 ⟨⟨929687500,962890625⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac616d63c863831c40b4e36b5ac262b58c6f2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLLLU : Verified 4 ⟨⟨929687500,996093750⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row4_UULUUULLLLUU row4_UULUUULLLLUL

end HeunSpectralTrees.Finite.High.Generated
