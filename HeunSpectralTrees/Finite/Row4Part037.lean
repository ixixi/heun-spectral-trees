module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULUUULUU : Verified 4 ⟨⟨1012695312,1029296875⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d63086c686b18434d630870b18436b84358c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULUUULUL : Verified 4 ⟨⟨996093750,1012695312⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c686e063034c686b4363031a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULUUULU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row4_UULUUULLULUUULUU row4_UULUUULLULUUULUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULUUULL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨62500000,93750000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d0c684e371871b8c22e371a635b18c2d0635b18c2c31ad8c616110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULUUUL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨62500000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULLULUUULU row4_UULUUULLULUUULL

end HeunSpectralTrees.Finite.High.Generated
