module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUULUUUU : Verified 0 ⟨⟨1190625000,1200000000⟩,⟨171875000,187500000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c610c6173084d6308630b18422c617308730b89c4262b18431858c2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUULUUUL : Verified 0 ⟨⟨1181250000,1190625000⟩,⟨171875000,187500000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac50c563084d686b422c56308630b18426b4358a116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUULUUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨171875000,187500000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUULUUULUUUU row0_ULUUUULUUUULUUULUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUULUULU : Verified 0 ⟨⟨1190625000,1200000000⟩,⟨171875000,187500000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac50c563084d686b422c56308630b18426b4358a116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUULUULL : Verified 0 ⟨⟨1181250000,1190625000⟩,⟨171875000,187500000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d684c6063422d686b14263031a116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUULUUL : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨171875000,187500000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUULUUULUULU row0_ULUUUULUUUULUUULUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUULUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUULUUULUUU row0_ULUUUULUUUULUUULUUL

end HeunSpectralTrees.Finite.High.Generated
