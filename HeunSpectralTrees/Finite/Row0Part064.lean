module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLLLU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨312500000,375000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ec70c5637030b1584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLLLL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨250000000,312500000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ac56e27136390c7026313703197031a131c09b189c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLLL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUUULLLLU row0_ULUUUUULLLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUUUUUUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e2c627110c7a63117bd318884c626350730b89c422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUUUUUUL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc2e2710e27163138884d710631b98422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUUUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUUUUUUUU row0_ULUUUULUUUUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUUUUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨218750000,250000000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e04e22e2631063114c60634263116b5358a831c08a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨218750000,250000000⟩,⟨750000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUUUUUUU row0_ULUUUULUUUUUUUUL

end HeunSpectralTrees.Finite.High.Generated
