module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULUUU : Verified 0 ⟨⟨900000000,975000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4e22e2631d10c616c62631d0713b89c1630b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULUUL : Verified 0 ⟨⟨900000000,975000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e20e27102c616c6302713881630b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULUU : Verified 0 ⟨⟨900000000,975000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row0_UUULULLULUUU row0_UUULULLULUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULUL : Verified 0 ⟨⟨900000000,975000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c6c7016b0c6301636303180b182)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLULU : Verified 0 ⟨⟨900000000,975000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row0_UUULULLULUU row0_UUULULLULUL

end HeunSpectralTrees.Finite.High.Generated
