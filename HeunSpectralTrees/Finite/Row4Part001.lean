module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUUULUUUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c4e0622c60626303110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUUULUUUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ad0e06c60634e16308630363031a2e1708630363031a630b1843181b1818d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUUULUUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row4_UUULLUUULUUUU row4_UUULLUUULUUUL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUUULUULU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c4c622c61626303110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUUULUULL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0c6d684c6863631a2d6863036b426b43181b1818d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUUULUUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row4_UUULLUUULUULU row4_UUULLUUULUULL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUUULUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row4_UUULLUUULUUU row4_UUULLUUULUUL

end HeunSpectralTrees.Finite.High.Generated
