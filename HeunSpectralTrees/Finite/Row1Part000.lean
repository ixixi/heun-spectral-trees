module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_UUU : Verified 1 ⟨⟨583333333,1166666667⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 12) (bits := 0x1c0ac702ba610e070287138830b1b818ae0509c058d0c27138810)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUUUUU : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4e2c62a7110c56)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUUUULUU : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0c2c6e710701630)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUUUULUL : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x18c4c62a0e7102c60616c5630a62b158d0631318a81738830b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUUUULU : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row1_UULUUUULUU row1_UULUUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_UULUUUULL : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ae0c602e06c6302638162b0c6177030b82)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUUUUL : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_UULUUUULU row1_UULUUUULL

set_option maxHeartbeats 20000000 in
theorem row1_UULUUUU : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row1_UULUUUUU row1_UULUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_UULUUULU : Verified 1 ⟨⟨875000000,1020833333⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c4c2c62710c606)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUUULL : Verified 1 ⟨⟨875000000,1020833333⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x1ad0c6c607017034e06302632c606163713883180b15a6303b185d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUUUL : Verified 1 ⟨⟨875000000,1020833333⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row1_UULUUULU row1_UULUUULL

set_option maxHeartbeats 20000000 in
theorem row1_UULUUU : Verified 1 ⟨⟨875000000,1166666667⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_UULUUUU row1_UULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUUUUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c610c606c6263116313188863034)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUUUUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ce2e27110d686c626311631813188863030b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUUUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row1_UULUULUUUUU row1_UULUULUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUUUL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2e610c606c62711631318886b434c61630863730b89c43181a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUUU : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 0 row1_UULUULUUUU row1_UULUULUUUL

end HeunSpectralTrees.Finite.High.Generated
