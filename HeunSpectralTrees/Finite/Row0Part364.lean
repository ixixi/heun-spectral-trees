module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLLUUUU : Verified 0 ⟨⟨787500000,825000000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2e3790c7a63197b18d39c4c84e36b586b15b185cc2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLLUUUL : Verified 0 ⟨⟨787500000,825000000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1aeb0c7032c62b6b1858630358c2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLLUUU : Verified 0 ⟨⟨787500000,825000000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULLUULLLUUUU row0_ULLUULLLUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLLUUL : Verified 0 ⟨⟨750000000,787500000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0e32d718638194c68630b8de426343d8c6116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLLUU : Verified 0 ⟨⟨750000000,825000000⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULLUULLLUUU row0_ULLUULLLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLLULUU : Verified 0 ⟨⟨787500000,825000000⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac616c6171388b0e71163531c08b6313188b858d09c0c684584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLLULUL : Verified 0 ⟨⟨787500000,825000000⟩,⟨0,31250000⟩,⟨750000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e22e7110e2631a11638131a18c616884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLLULU : Verified 0 ⟨⟨787500000,825000000⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULLUULLLULUU row0_ULLUULLLULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLLULL : Verified 0 ⟨⟨750000000,787500000⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ae10f16318884e363586b185b185c4e22c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLLUL : Verified 0 ⟨⟨750000000,825000000⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULLUULLLULU row0_ULLUULLLULL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLLU : Verified 0 ⟨⟨750000000,825000000⟩,⟨0,125000000⟩,⟨750000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULLUULLLUU row0_ULLUULLLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLLL : Verified 0 ⟨⟨750000000,825000000⟩,⟨0,125000000⟩,⟨500000000,750000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4f422e342638d8d6110f0a71318cb6381e5358d0c632982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULLL : Verified 0 ⟨⟨750000000,825000000⟩,⟨0,125000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULLUULLLU row0_ULLUULLLL

end HeunSpectralTrees.Finite.High.Generated
