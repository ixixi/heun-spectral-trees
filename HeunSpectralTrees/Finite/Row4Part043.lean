module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLLUUUUUU : Verified 4 ⟨⟨962890625,996093750⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c626c6263132d68731883631381c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLLUUUUUL : Verified 4 ⟨⟨962890625,996093750⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634c6263132c7036381a7038131818c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLLUUUUU : Verified 4 ⟨⟨962890625,996093750⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row4_UULUUULLLUUUUUU row4_UULUUULLLUUUUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLLUUUUL : Verified 4 ⟨⟨962890625,996093750⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c626e3631a2e6313631318990c6336313189963181b1898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLLUUUU : Verified 4 ⟨⟨962890625,996093750⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row4_UULUUULLLUUUUU row4_UULUUULLLUUUUL

end HeunSpectralTrees.Finite.High.Generated
