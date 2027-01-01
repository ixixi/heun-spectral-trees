module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUUUUUUUU : Verified 0 ⟨⟨1190625000,1200000000⟩,⟨171875000,187500000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d63084d686b422c56308630b18426b4358c2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUUUUUUUL : Verified 0 ⟨⟨1181250000,1190625000⟩,⟨171875000,187500000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d684c6063422d686b14263435a116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUUUUUUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨171875000,187500000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUULLUUUUUUUU row0_ULUUUULUUULLUUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUUUUUUL : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨171875000,187500000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c604c7022c60634270318116c686b4263031a116b4358a131a1ad08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUUUUUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUULLUUUUUUU row0_ULUUUULUUULLUUUUUUL

end HeunSpectralTrees.Finite.High.Generated
