module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLULUUUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨93750000,125000000⟩,⟨687500000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0d686c606b8432c73036b431858c2190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLULUUUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨93750000,125000000⟩,⟨625000000,687500000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0d686c606b432c713630358c2190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLULUUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLLLULUUUUU row0_ULUUULLLLULUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLULUUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨62500000,93750000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c636389a28)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLULUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨62500000,125000000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLLLULUUUU row0_ULUUULLLLULUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLULUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨62500000,125000000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1e631228c6363197131c4c863181b18c4cb1cd8c0d686422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLULUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLLLULUUU row0_ULUUULLLLULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLULUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c48c6179863038cb18c4c22e270a471b8cb1c2c38dc658e16114)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLLULU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULLLLULUU row0_ULUUULLLLULUL

end HeunSpectralTrees.Finite.High.Generated
