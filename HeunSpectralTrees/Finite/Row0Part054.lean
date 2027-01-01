module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UULLUULLUUU : Verified 0 ⟨⟨825000000,900000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e04e0632e0631a63138190e0701630b63135c0b18582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UULLUULLUULU : Verified 0 ⟨⟨825000000,900000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e2d630a0c62738816e0630163cbd8c642631813818c708b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UULLUULLUULL : Verified 0 ⟨⟨825000000,900000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c622e27116c702631a116381318c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UULLUULLUUL : Verified 0 ⟨⟨825000000,900000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row0_UULLUULLUULU row0_UULLUULLUULL

set_option maxHeartbeats 20000000 in
theorem row0_UULLUULLUU : Verified 0 ⟨⟨825000000,900000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row0_UULLUULLUUU row0_UULLUULLUUL

set_option maxHeartbeats 20000000 in
theorem row0_UULLUULLUL : Verified 0 ⟨⟨825000000,900000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c2e16f6b5a0e2630b6318531c2982c6163b1c86b1b1858c16)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UULLUULLU : Verified 0 ⟨⟨825000000,900000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row0_UULLUULLUU row0_UULLUULLUL

set_option maxHeartbeats 20000000 in
theorem row0_UULLUULLLU : Verified 0 ⟨⟨750000000,825000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d6c61630b0c70b6385b1c0582c61703808631b185ac16)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UULLUULLLL : Verified 0 ⟨⟨750000000,825000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ac630e363182c708631c16)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UULLUULLL : Verified 0 ⟨⟨750000000,825000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row0_UULLUULLLU row0_UULLUULLLL

set_option maxHeartbeats 20000000 in
theorem row0_UULLUULL : Verified 0 ⟨⟨750000000,900000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row0_UULLUULLU row0_UULLUULLL

end HeunSpectralTrees.Finite.High.Generated
