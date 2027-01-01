module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULLUUULUUUU : Verified 0 ⟨⟨825000000,900000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c6e272c7027136313190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUUULUUUL : Verified 0 ⟨⟨825000000,900000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c684c631a2c702638116c687b18c2631b81c0d17035a13818d08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUUULUUU : Verified 0 ⟨⟨825000000,900000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULLUUULUUUU row0_ULLUUULUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUUULUULU : Verified 0 ⟨⟨825000000,900000000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c6862b4c7027132c6162b6b143185a631a131c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUUULUULL : Verified 0 ⟨⟨825000000,900000000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c6863434c702638132c6863436b1843158c21a630358c613181ac610990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUUULUUL : Verified 0 ⟨⟨825000000,900000000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULLUUULUULU row0_ULLUUULUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUUULUU : Verified 0 ⟨⟨825000000,900000000⟩,⟨250000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULLUUULUUU row0_ULLUUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUUULULU : Verified 0 ⟨⟨825000000,900000000⟩,⟨250000000,500000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1d4c631a0c763d02d63630b582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUUULULL : Verified 0 ⟨⟨825000000,900000000⟩,⟨250000000,500000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1f4c632c79631b18ca0c70a631850630b89c4432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUUULUL : Verified 0 ⟨⟨825000000,900000000⟩,⟨250000000,500000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULLUUULULU row0_ULLUUULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUUULU : Verified 0 ⟨⟨825000000,900000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULLUUULUU row0_ULLUUULUL

end HeunSpectralTrees.Finite.High.Generated
