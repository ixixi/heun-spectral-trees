module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLUUUUUUU : Verified 0 ⟨⟨862500000,900000000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c604c631a2e063426318116c6063427b18d163035a13818d08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLUUUUUUL : Verified 0 ⟨⟨862500000,900000000⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c4e22e27116c62711631388b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLUUUUUU : Verified 0 ⟨⟨862500000,900000000⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULLUULLUUUUUUU row0_ULLUULLUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLUUUUULUU : Verified 0 ⟨⟨881250000,900000000⟩,⟨62500000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0d686d68630b18434c606b426b43158c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLUUUUULUL : Verified 0 ⟨⟨862500000,881250000⟩,⟨62500000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c686d686b1434e0634263035a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLUUUUULU : Verified 0 ⟨⟨862500000,900000000⟩,⟨62500000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULLUULLUUUUULUU row0_ULLUULLUUUUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLUUUUULL : Verified 0 ⟨⟨862500000,900000000⟩,⟨62500000,93750000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6c62b4e263132c6363181a631318c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLUUUUUL : Verified 0 ⟨⟨862500000,900000000⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULLUULLUUUUULU row0_ULLUULLUUUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLUUUUU : Verified 0 ⟨⟨862500000,900000000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULLUULLUUUUUU row0_ULLUULLUUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLUUUULU : Verified 0 ⟨⟨825000000,862500000⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ae610c573086e271171388b6313188b1c098c4584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLUUUULL : Verified 0 ⟨⟨825000000,862500000⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18f4c632f631a738990c6363185a713189963185b1818d0d31c098c604c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLUUUUL : Verified 0 ⟨⟨825000000,862500000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULLUULLUUUULU row0_ULLUULLUUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLUUUU : Verified 0 ⟨⟨825000000,900000000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULLUULLUUUUU row0_ULLUULLUUUUL

end HeunSpectralTrees.Finite.High.Generated
