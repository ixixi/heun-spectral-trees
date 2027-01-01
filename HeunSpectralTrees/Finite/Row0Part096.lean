module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLULLUUU : Verified 0 ⟨⟨1134375000,1143750000⟩,⟨125000000,140625000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d63086d6308630b18434d686b436b4358c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLULLUUL : Verified 0 ⟨⟨1125000000,1134375000⟩,⟨125000000,140625000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18d0d686d686b434c61730863435a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLULLUU : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨125000000,140625000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUULLLULLUUU row0_ULUUUULUUUULLLULLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLULLUL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨125000000,140625000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c610c606b434c56308630b18422c686b436b4358a1a630b98431a1ad0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLULLU : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUULLLULLUU row0_ULUUUULUUUULLLULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLULLLU : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨125000000,140625000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c606c6063434c616318631b18c22c606b4363435a1a630318131a1ad0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLULLLL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨125000000,140625000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d63084c636381a2c60630363031a1a62b18c318d8c6110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLULLL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUULLLULLLU row0_ULUUUULUUUULLLULLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLULL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUUUULLLULLU row0_ULUUUULUUUULLLULLL

end HeunSpectralTrees.Finite.High.Generated
