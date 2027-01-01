module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLLLU : Verified 0 ⟨⟨900000000,975000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c4c72e263110c616b630b582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLLLL : Verified 0 ⟨⟨900000000,975000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c6170b4c63630b185a0c630a6318536b818c05318c2982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLLL : Verified 0 ⟨⟨900000000,975000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row0_UUULULLLLLU row0_UUULULLLLLL

set_option maxHeartbeats 20000000 in
theorem row0_UUULLUU : Verified 0 ⟨⟨1050000000,1200000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x18ed70c63102c63026363439630b8185389b18c09c84d630a762b1c18502)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated
