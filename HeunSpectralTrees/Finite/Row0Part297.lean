module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULUUULUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨187500000,250000000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c6c6863434f631a2c6286314362b8984315c4c21a631b18a18d0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULUUULULUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,187500000⟩,⟨437500000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e263132f3990c6263137138996313188b1898c4582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULUUULULUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,187500000⟩,⟨375000000,437500000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1cc632f190c73631963539c582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULUUULULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUULULUUULULUU row0_ULUULULUUULULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULUUULULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4f2e363ca0f631a63997b8d3898c4c84c636b58631bcb9cd8c6422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULUUULUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUULULUUULULU row0_ULUULULUUULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULUUULU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨125000000,250000000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row0_ULUULULUUULUU row0_ULUULULUUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULUUULL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨125000000,250000000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c571063c14c463197138c318dad60a0c62a62b18de502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULUUUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUULULUUULU row0_ULUULULUUULL

end HeunSpectralTrees.Finite.High.Generated
