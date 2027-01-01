module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUULUUUUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2e710e271163138c84d6b6b1586b15b58c2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUULUUUUL : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c6c630c6363182c636358631b1ac14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUULUUUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULLLUUULUUUUU row0_ULUUULLLUUULUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUULUUUL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6c630e37182c636318631b18c14c617388738b9c42631b1ac31adad6116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUULUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLLUUULUUUU row0_ULUUULLLUUULUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUULUULU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ae20d7102c62631871b18c14c6263106313188163535a83189ad40a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUULUULL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d682e263106b8816d7106b8c1631318831898c40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUULUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLLUUULUULU row0_ULUUULLLUUULUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLLUUULUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLLUUULUUU row0_ULUUULLLUUULUUL

end HeunSpectralTrees.Finite.High.Generated
