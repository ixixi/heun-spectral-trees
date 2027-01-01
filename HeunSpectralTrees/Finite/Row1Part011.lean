module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLLUUU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18ed634c62632c63630b1a6313990c6263713963131b1898c82)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLLUULUU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18ec70d636b184c60636b1b58c22c606b4263035a116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLLUULUL : Verified 1 ⟨⟨947916666,984374999⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ac70c636b184c60636b1b58c22e06302630318116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLLUULU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row1_UULUULLLUULUU row1_UULUULLLUULUL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLLUULLU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ac610c6163084c686b426e16308630b1c4263035a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLLUULLL : Verified 1 ⟨⟨947916666,984374999⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ad0c6163084c606b426d68630b18427031a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLLUULL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row1_UULUULLLUULLU row1_UULUULLLUULLL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLLUUL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row1_UULUULLLUULU row1_UULUULLLUULL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLLUU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row1_UULUULLLUUU row1_UULUULLLUUL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLLULU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4c72c63a73190c616b730b582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLLULLU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c6363194c61631b18ca0e271171318886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLLULLL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ac7014e27116c763031a6318138990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLLULL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row1_UULUULLLULLU row1_UULUULLLULLL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLLUL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row1_UULUULLLULU row1_UULUULLLULL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLLU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row1_UULUULLLUU row1_UULUULLLUL

end HeunSpectralTrees.Finite.High.Generated
