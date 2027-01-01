module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLULUUUUU : Verified 1 ⟨⟨1084635416,1093750000⟩,⟨125000000,140625000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d6284d6286b18426c6863436b435a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLULUUUUL : Verified 1 ⟨⟨1075520833,1084635416⟩,⟨125000000,140625000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c606c6863434e0703703181a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLULUUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨125000000,140625000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUULULLULUUUUU row1_ULUUUULUULULLULUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLULUUUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨125000000,140625000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c56e07034c63631a2c60634363435a1a70381b1818c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLULUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUULULLULUUUU row1_ULUUUULUULULLULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLULUULU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨125000000,140625000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e06e063034c62638132c60630263435a1370318131818d0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLULUULL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨125000000,140625000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634c63631a2c703703181a631b1c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLULUUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUULULLULUULU row1_ULUUUULUULULLULUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLULUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUULULLULUUU row1_ULUUUULUULULLULUUL

end HeunSpectralTrees.Finite.High.Generated
