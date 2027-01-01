module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLULU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c76394c6163b1ca0e26301630b63185318582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLULLU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2c6063c14d6380a6c61634318ca70b818c0530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLULLL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad6c701630b4e16b6303180b185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLULL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row0_UUULULLLULLU row0_UUULULLLULLL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLUL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row0_UUULULLLULU row0_UUULULLLULL

end HeunSpectralTrees.Finite.High.Generated
