module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULLUUUU : Verified 1 ⟨⟨729166666,875000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c5634c72c576b88380b815a71390)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULLUUULUU : Verified 1 ⟨⟨802083333,875000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ad610e636397b18d3898c84c5636b14381a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULLUUULULU : Verified 1 ⟨⟨802083333,875000000⟩,⟨250000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4e22e27116c63026318116381388b0c61631ca63cb18d8e50730b89c4432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULLUUULULL : Verified 1 ⟨⟨802083333,875000000⟩,⟨250000000,500000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c6c616b0c77d063432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULLUUULUL : Verified 1 ⟨⟨802083333,875000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row1_ULLUUULULU row1_ULLUUULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULLUUULU : Verified 1 ⟨⟨802083333,875000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULLUUULUU row1_ULLUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULLUUULL : Verified 1 ⟨⟨729166666,802083333⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c6e0632d6363531858631b18c68318c2194d6bd84263818d16)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULLUUUL : Verified 1 ⟨⟨729166666,875000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULLUUULU row1_ULLUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULLUUU : Verified 1 ⟨⟨729166666,875000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULLUUUU row1_ULLUUUL

end HeunSpectralTrees.Finite.High.Generated
