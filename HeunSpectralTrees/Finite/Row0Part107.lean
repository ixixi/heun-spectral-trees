module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULULUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨218750000,250000000⟩,⟨812500000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce20e7106c6863432c62631363131a98738839c4190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULULUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨218750000,250000000⟩,⟨750000000,812500000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c626c627132e06370381a631318990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨218750000,250000000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUULULULUU row0_ULUUUULUUULULULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULULLUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨187500000,218750000⟩,⟨812500000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6f2c637194c63719631b18ca0d6b6b5a6b5b58ad02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULULLUL : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨187500000,218750000⟩,⟨750000000,812500000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ef2f794f7971bca0c63631a631b5ad02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULULLU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUULULULLUU row0_ULUUUULUUULULULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULULLL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c614c617b0a0d7a71b18d02f617bca7bcbde50631b18d318d8d6814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULULL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUULULULLU row0_ULUUUULUUULULULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULULUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULUUULULULU row0_ULUUUULUUULULULL

end HeunSpectralTrees.Finite.High.Generated
