module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUULUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x18c4c648c62706331188b18c443730318c45c621a2fcdc68940)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUULL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 1) (bits := 0x1)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUUUUUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨218750000,250000000⟩,⟨625000000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c2c63790c6363197389b18c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUUUUUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,218750000⟩,⟨625000000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c6c604c622c626313638d10c626381371318996381318c09b1898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUUUUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULLULUUUUUUU row1_ULUUULLULUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUUUUUL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ec2c6263190c6871971b188318c84d6308630b18d8422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUUUUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLULUUUUUU row1_ULUUULLULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUUUUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c50c57b084c63422c61713086313cb1c69c4426343158c2110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUUUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLULUUUUU row1_ULUUULLULUUUUL

end HeunSpectralTrees.Finite.High.Generated
