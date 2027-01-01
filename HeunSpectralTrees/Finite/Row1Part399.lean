module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULLLULU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac610d6286c617308630b18434c6173086343180b738b89c4439c41ce05a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULLLULLU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18f4f71a0c6373982e3631a631b18d071389b1898c4c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULLLULLL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c620c6363182d7a7b8d06b1b9cc14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULLLULL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULULLLULLU row1_ULUUULULLLULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULLLUL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULULLLULU row1_ULUUULULLLULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULLLLU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2e2710c6263016318131c0884d63107030b1898e422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULLLLL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c630a0c6363182d70638163181318c0886303181b18a98c2c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULLLL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULULLLLU row1_ULUUULULLLLL

end HeunSpectralTrees.Finite.High.Generated
