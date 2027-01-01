module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLLLUUUU : Verified 3 ⟨⟨988636363,1022727272⟩,⟨93750000,125000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ef2e27137138990e363426318d163185b1c0d318dc0e06884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLLLUUUL : Verified 3 ⟨⟨988636363,1022727272⟩,⟨62500000,93750000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c632c6271b18d10c6271b8d16381318d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLLLUUU : Verified 3 ⟨⟨988636363,1022727272⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row3_UULUUULLLLUUUU row3_UULUUULLLLUUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLLLUUL : Verified 3 ⟨⟨988636363,1022727272⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1af2c6263d10c6311631318884d6b635389c58738b89c5b18d8c698c6c634422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLLLUU : Verified 3 ⟨⟨988636363,1022727272⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row3_UULUUULLLLUUU row3_UULUUULLLLUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLLLUL : Verified 3 ⟨⟨954545454,988636363⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c2c616d6388638318c40b4e371b58ac2630b185c4c632132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLLLU : Verified 3 ⟨⟨954545454,1022727272⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row3_UULUUULLLLUU row3_UULUUULLLLUL

end HeunSpectralTrees.Finite.High.Generated
