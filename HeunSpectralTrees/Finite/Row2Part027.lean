module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULLUU : Verified 2 ⟨⟨984375000,1054687500⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c7614c76163138ba185a0e26315ad02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULLULU : Verified 2 ⟨⟨984375000,1054687500⟩,⟨156250000,187500000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18ac7107814e8743631c17131a8398d41b5c418e20ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULLULLUU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2f794c636319631b18ca0c63631a6b5b1858c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULLULLUL : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1ad6c6a63530c6371318582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULLULLU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨125000000,156250000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row2_UULUUULULLULLUU row2_UULUUULULLULLUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULLULLL : Verified 2 ⟨⟨984375000,1019531250⟩,⟨125000000,156250000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1f0c632e26b18d0731a814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULLULL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨125000000,156250000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULULLULLU row2_UULUUULULLULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULLUL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULULLULU row2_UULUUULULLULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULLU : Verified 2 ⟨⟨984375000,1054687500⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULULLUU row2_UULUUULULLUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULLLU : Verified 2 ⟨⟨984375000,1054687500⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ec562b4c631a2c6162b6319638388b1c1c45b1858aca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULLLLUU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨156250000,187500000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1e0e22f07116e631063881731a835c40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULLLLUL : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨125000000,156250000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18d4e27130c70638832c63631a6315b158c2d07131a83898c54194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULLLLU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULULLLLUU row2_UULUUULULLLLUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULLLLL : Verified 2 ⟨⟨984375000,1019531250⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1e0e82e263d07318814f617030b8185a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULLLL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULULLLLU row2_UULUUULULLLLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULLL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULULLLU row2_UULUUULULLLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULULLU row2_UULUUULULLL

end HeunSpectralTrees.Finite.High.Generated
