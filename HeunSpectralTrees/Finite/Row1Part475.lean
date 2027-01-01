module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULUUULUUU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c61630a6c61630a630b1818530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULUUULUUL : Verified 1 ⟨⟨984374999,1020833333⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6302638116c63026381163031a13818c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULUUULUU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨125000000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULUULLULUUULUUU row1_ULUULLULUUULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULUUULUL : Verified 1 ⟨⟨984374999,1020833333⟩,⟨125000000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c6f2c6363194c6363196381b18ca0c636b5a6b5b1858c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULUUULU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUULLULUUULUU row1_ULUULLULUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULUUULLU : Verified 1 ⟨⟨947916666,984374999⟩,⟨125000000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ef2c6363194c636319631b18ca0c6a63536b185358c2982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULUUULLL : Verified 1 ⟨⟨947916666,984374999⟩,⟨125000000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6c614c6171bca0e271371318982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULUUULL : Verified 1 ⟨⟨947916666,984374999⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUULLULUUULLU row1_ULUULLULUUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULUUUL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULLULUUULU row1_ULUULLULUUULL

end HeunSpectralTrees.Finite.High.Generated
