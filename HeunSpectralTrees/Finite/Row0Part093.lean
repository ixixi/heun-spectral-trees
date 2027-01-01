module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLUUULUU : Verified 0 ⟨⟨1153125000,1162500000⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d684d62862b18426c686b426b4358a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLUUULUL : Verified 0 ⟨⟨1143750000,1153125000⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c684d686b426c60634363035a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLUUULU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUULLLUUULUU row0_ULUUUULUUUULLLUUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLUUULL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c606c6063434c703703181a2c686b426b435a1363031a1b181ad0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLLUUUL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUULLLUUULU row0_ULUUUULUUUULLLUUULL

end HeunSpectralTrees.Finite.High.Generated
