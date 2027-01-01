module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UUULLULUU : Verified 4 ⟨⟨796875000,929687500⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4c622e07703a743b1a110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLULULUU : Verified 4 ⟨⟨863281250,929687500⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c4e632e06263b8110e163086e26311630b63139b1898cc8630b1c432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLULULUL : Verified 4 ⟨⟨863281250,929687500⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ae14d63631ca0c6a71370b18535c2982d7388630b98c4416)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLULULU : Verified 4 ⟨⟨863281250,929687500⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row4_UUULLULULUU row4_UUULLULULUL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLULULL : Verified 4 ⟨⟨796875000,863281250⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c70f70b182e16388870b1b185ac14c702703a116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLULUL : Verified 4 ⟨⟨796875000,929687500⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row4_UUULLULULU row4_UUULLULULL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLULU : Verified 4 ⟨⟨796875000,929687500⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row4_UUULLULUU row4_UUULLULUL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLULLUU : Verified 4 ⟨⟨863281250,929687500⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c610d6b084c61636b18422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLULLULU : Verified 4 ⟨⟨863281250,929687500⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1cc6e72c62736313190e27116b6313188b18582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLULLULL : Verified 4 ⟨⟨863281250,929687500⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ac6c6a630b0ea6b18506b18432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLULLUL : Verified 4 ⟨⟨863281250,929687500⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row4_UUULLULLULU row4_UUULLULLULL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLULLU : Verified 4 ⟨⟨863281250,929687500⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row4_UUULLULLUU row4_UUULLULLUL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLULLL : Verified 4 ⟨⟨796875000,863281250⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1d0e170b184e06363b1858c22c630a63516)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLULL : Verified 4 ⟨⟨796875000,929687500⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row4_UUULLULLU row4_UUULLULLL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUL : Verified 4 ⟨⟨796875000,929687500⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row4_UUULLULU row4_UUULLULL

end HeunSpectralTrees.Finite.High.Generated
