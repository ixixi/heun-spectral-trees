module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLLLUUUU : Verified 0 ⟨⟨937500000,975000000⟩,⟨31250000,62500000⟩,⟨875000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d684c630363181a2d686b4263181b18c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLLLUUUL : Verified 0 ⟨⟨937500000,975000000⟩,⟨31250000,62500000⟩,⟨750000000,875000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c0c604e3631a2c60630271b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLLLUUU : Verified 0 ⟨⟨937500000,975000000⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULULULLLLLUUUU row0_ULULULLLLLUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLLLUUL : Verified 0 ⟨⟨937500000,975000000⟩,⟨0,31250000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c620c6263102c626310630318131818c2814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLLLUU : Verified 0 ⟨⟨937500000,975000000⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULULULLLLLUUU row0_ULULULLLLLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLLLULUU : Verified 0 ⟨⟨900000000,937500000⟩,⟨31250000,62500000⟩,⟨875000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0e17084c630363181a2d6870b84263181b18c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLLLULUL : Verified 0 ⟨⟨900000000,937500000⟩,⟨31250000,62500000⟩,⟨750000000,875000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c604e0631a2c630271b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLLLULU : Verified 0 ⟨⟨900000000,937500000⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULULULLLLLULUU row0_ULULULLLLLULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLLLULL : Verified 0 ⟨⟨900000000,937500000⟩,⟨0,31250000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263110c630a63035a11638531818c0884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLLLUL : Verified 0 ⟨⟨900000000,937500000⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULULULLLLLULU row0_ULULULLLLLULL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLLLU : Verified 0 ⟨⟨900000000,975000000⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULULULLLLLUU row0_ULULULLLLLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLLLLU : Verified 0 ⟨⟨937500000,975000000⟩,⟨0,62500000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c602e707138814ea635070b18531898e04422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLLLLL : Verified 0 ⟨⟨900000000,937500000⟩,⟨0,62500000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c71738884d63086b185358c2822)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLLLL : Verified 0 ⟨⟨900000000,975000000⟩,⟨0,62500000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULULULLLLLLU row0_ULULULLLLLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLLL : Verified 0 ⟨⟨900000000,975000000⟩,⟨0,62500000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULULULLLLLU row0_ULULULLLLLL

end HeunSpectralTrees.Finite.High.Generated
