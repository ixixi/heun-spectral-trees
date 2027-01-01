module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLLUULUU : Verified 0 ⟨⟨900000000,937500000⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac614c61630a0e063026318d163031a138d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLLUULUL : Verified 0 ⟨⟨900000000,937500000⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263110c6063027031811630318131818c0884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLLUULU : Verified 0 ⟨⟨900000000,937500000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULULULLLLUULUU row0_ULULULLLLUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLLUULL : Verified 0 ⟨⟨900000000,937500000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c54d630a0c6a6318502c62631163131888630b18531858c2814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLLUUL : Verified 0 ⟨⟨900000000,937500000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULULULLLLUULU row0_ULULULLLLUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLLULU : Verified 0 ⟨⟨937500000,975000000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0d7084e063132e26350635358c28371318831a9ac614194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLLULL : Verified 0 ⟨⟨900000000,937500000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c604c7032d635a71b1ad06b883898d4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLLUL : Verified 0 ⟨⟨900000000,975000000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULULULLLLULU row0_ULULULLLLULL

end HeunSpectralTrees.Finite.High.Generated
