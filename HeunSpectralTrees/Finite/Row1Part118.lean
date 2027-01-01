module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLLLUUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,132812500⟩,⟨906250000,937500000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x188c604c620c60630263102c686b4263506b435a1358c2816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLLLUUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,132812500⟩,⟨875000000,906250000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e0c6227102c606302631063031a1318816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLLLUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,132812500⟩,⟨875000000,937500000⟩,⟨812500000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULULULLLLLUUU row1_ULUUUULUUUULULULLLLLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLLLUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,132812500⟩,⟨875000000,937500000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc0e2602c62606313816e263116308631383189c0b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLLLU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,132812500⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULULLLLLUU row1_ULUUUULUUUULULULLLLLUL

end HeunSpectralTrees.Finite.High.Generated
