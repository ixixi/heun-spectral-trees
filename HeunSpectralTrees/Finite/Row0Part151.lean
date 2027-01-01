module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUUUUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨218750000,250000000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ae2610c6261638138884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUUUUUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,218750000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c684c622d686b142638110c686b1426381162b1843185ec2131a1ad0884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUUUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULULUUUUUUU row0_ULUUUULULUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUUUUULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨218750000,250000000⟩,⟨625000000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c2c62710c6271163b181318884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUUUUULLU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,218750000⟩,⟨687500000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac50d6284c6063422c617b08630bd8426b4358a110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUUUUULLL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,218750000⟩,⟨625000000,687500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c684c7022d62862b18427031a110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUUUUULL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,218750000⟩,⟨625000000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULULUUUUULLU row0_ULUUUULULUUUUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUUUUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULULUUUUULU row0_ULUUUULULUUUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULULUUUUUU row0_ULUUUULULUUUUUL

end HeunSpectralTrees.Finite.High.Generated
