module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLLUULUU : Verified 4 ⟨⟨962890625,996093750⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac620d63102c61630871318814c7063417318831c0a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLLUULUL : Verified 4 ⟨⟨962890625,996093750⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2d690c6063014c6063016303180a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLLUULU : Verified 4 ⟨⟨962890625,996093750⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row4_UULUULLLUULUU row4_UULUULLLUULUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLLUULL : Verified 4 ⟨⟨929687500,962890625⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0e07014e070163431a0a6c6170380a7030b181c0532)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLLUUL : Verified 4 ⟨⟨929687500,996093750⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row4_UULUULLLUULU row4_UULUULLLUULL

end HeunSpectralTrees.Finite.High.Generated
