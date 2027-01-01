module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLLUUULU : Verified 4 ⟨⟨962890625,996093750⟩,⟨62500000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e32e063190c6873181963131ac3181ae0c86)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLLUUULL : Verified 4 ⟨⟨962890625,996093750⟩,⟨62500000,93750000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c622c6270318116c62639973188318d8c68b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLLUUUL : Verified 4 ⟨⟨962890625,996093750⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row4_UULUUULLLUUULU row4_UULUUULLLUUULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLLUULUU : Verified 4 ⟨⟨929687500,962890625⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c632e371a638d10c7363d173189b1898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLLUULUL : Verified 4 ⟨⟨929687500,962890625⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac616c6263110c636311631b98c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLLUULU : Verified 4 ⟨⟨929687500,962890625⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row4_UULUUULLLUULUU row4_UULUUULLLUULUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLLUULL : Verified 4 ⟨⟨929687500,962890625⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e2c63110c63117318886e163188863188b1898c6434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLLUUL : Verified 4 ⟨⟨929687500,962890625⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULLLUULU row4_UULUUULLLUULL

end HeunSpectralTrees.Finite.High.Generated
