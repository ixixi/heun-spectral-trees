module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUUUUUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ae2610e061631b1c84e0631c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUUUUUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6f2e0636390e06363196b83189b818c84c763187031b1858c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUUUUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULUUUUUU row1_ULUUULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUUUUL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c614c63631b0a0c62631d02e26315063816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUUUU : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULUUUUU row1_ULUUULUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUUUL : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c2c68614c62616c6386162b631b1d84318e0b18a185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUUU : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULUUUU row1_ULUUULUUUL

end HeunSpectralTrees.Finite.High.Generated
