module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLLUUUUU : Verified 4 ⟨⟨962890625,996093750⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ae20c682e2631063814e6310634163131a831c40a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLLUUUUL : Verified 4 ⟨⟨929687500,962890625⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c0c2c687014e061634380a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLLUUUU : Verified 4 ⟨⟨929687500,996093750⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row4_UULUULLLUUUUU row4_UULUULLLUUUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLLUUULUU : Verified 4 ⟨⟨962890625,996093750⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4c627110c626b502e27163131888730b189c4414)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLLUUULUL : Verified 4 ⟨⟨962890625,996093750⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4d6a0e263102c61638863135a814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLLUUULU : Verified 4 ⟨⟨962890625,996093750⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row4_UULUULLLUUULUU row4_UULUULLLUUULUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLLUUULL : Verified 4 ⟨⟨929687500,962890625⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0c682d6308638814d71062b1842634358c2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLLUUUL : Verified 4 ⟨⟨929687500,996093750⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row4_UULUULLLUUULU row4_UULUULLLUUULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLLUUU : Verified 4 ⟨⟨929687500,996093750⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row4_UULUULLLUUUU row4_UULUULLLUUUL

end HeunSpectralTrees.Finite.High.Generated
