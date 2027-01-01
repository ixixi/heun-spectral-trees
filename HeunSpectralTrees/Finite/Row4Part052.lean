module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUULULLUU : Verified 4 ⟨⟨929687500,996093750⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ef2c76394c63639631b1ca0e271630b18506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULULLULU : Verified 4 ⟨⟨929687500,996093750⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac614c7022e061630380a63031a110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULULLULL : Verified 4 ⟨⟨929687500,996093750⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d684c763422d6308630b18426b435e110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULULLUL : Verified 4 ⟨⟨929687500,996093750⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row4_UULUULULLULU row4_UULUULULLULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUULULLU : Verified 4 ⟨⟨929687500,996093750⟩,⟨250000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row4_UULUULULLUU row4_UULUULULLUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUULULLL : Verified 4 ⟨⟨929687500,996093750⟩,⟨250000000,500000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac61790c616b4318c84e8631842703a116e17bc8630b1d8e42634358a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULULL : Verified 4 ⟨⟨929687500,996093750⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row4_UULUULULLU row4_UULUULULLL

end HeunSpectralTrees.Finite.High.Generated
