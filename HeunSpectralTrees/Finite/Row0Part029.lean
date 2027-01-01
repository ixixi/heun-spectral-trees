module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLULLUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c610c686c6163863032e271171388862b18437138b158c31a194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLULLUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c610c606e27171388862b1434d628630b98426318132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLULLU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 0 row0_UUULUULLULLUU row0_UUULUULLULLUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLULLLUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨500000000,625000000⟩,⟨875000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c74e2632f63a713190e2711630b71388b18582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLULLLUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨500000000,625000000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622e263116c61630a6313188b0c61630a6313188b630b18531858c2982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLULLLUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨500000000,625000000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row0_UUULUULLULLLUUU row0_UUULUULLULLLUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLULLLUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨500000000,625000000⟩,⟨750000000,875000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4c626c6a63530c6a631363531a982d630a6b1850630b5b89ac16)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLULLLU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row0_UUULUULLULLLUU row0_UUULUULLULLLUL

end HeunSpectralTrees.Finite.High.Generated
