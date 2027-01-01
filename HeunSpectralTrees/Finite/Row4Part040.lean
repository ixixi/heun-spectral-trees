module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULULLUU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c63032c636318194c630363031a19630b818c05a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULULLUL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨62500000,93750000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4e363022e6310631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULULLU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨62500000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULLULULLUU row4_UULUUULLULULLUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULULLLU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac614c616380a6e070163031c0b63181b181ae0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULULLLL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨62500000,93750000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c632c7194e06381970318ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULULLL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨62500000,125000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULLULULLLU row4_UULUUULLULULLLL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULULL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row4_UULUUULLULULLU row4_UULUUULLULULLL

end HeunSpectralTrees.Finite.High.Generated
