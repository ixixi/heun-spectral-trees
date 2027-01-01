module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUUULU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨218750000,250000000⟩,⟨750000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ac62610c60616b838884d6870163b143180a7131843985cc2131a1af0884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUUULLUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c622f7a63110f7a6311631b18d3de884e717138863138b1898c4422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUUULLUL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e2c62710c6271163d318884c617308730b89c422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUUULLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUUUULLUU row0_ULUUUULUUUUUULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUUULLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4c620c622e617388738814c6a6b150638117138b189c4431898d40a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUUULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,218750000⟩,⟨750000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUUUULLU row0_ULUUUULUUUUUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUUUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULUUUUUULU row0_ULUUUULUUUUUULL

end HeunSpectralTrees.Finite.High.Generated
