module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULUUUUUU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ce0e263106c70270318132c62631063135a8363131a831a9ae14190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULUUUUUL : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18f0d7184c63631a2e0630263031a137031813818d0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULUUUUU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨109375000,125000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row2_UULUUULLULUUUUUU row2_UULUUULLULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULUUUULU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0c622e7063116c6073817383898c40b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULUUUULL : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c6e32c6363194c62631163131c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULUUUUL : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨109375000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row2_UULUUULLULUUUULU row2_UULUUULLULUUUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULUUUU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨109375000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULLULUUUUU row2_UULUUULLULUUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULUUULUU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18d0e706e707318832e710631318837318831898d4190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULUUULUL : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18f0c634c78631a2c6270318137038131818c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULUUULU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨93750000,109375000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row2_UULUUULLULUUULUU row2_UULUUULLULUUULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULUUULL : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨93750000,109375000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c626e0631a2c66313631318990c6303703181963181b181ae0c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULUUUL : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨93750000,109375000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULLULUUULU row2_UULUUULLULUUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULUUU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULLULUUUU row2_UULUUULLULUUUL

end HeunSpectralTrees.Finite.High.Generated
