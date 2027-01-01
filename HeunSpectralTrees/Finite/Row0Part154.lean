module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULUUULUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,187500000⟩,⟨625000000,687500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ef2c63190c6363197318c84c57b08730b18d8422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULUUULUL : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,187500000⟩,⟨625000000,687500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ef2c7190c6363196318c84c617b087b0b18de422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULUUULU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,187500000⟩,⟨625000000,687500000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULULUULUUULUU row0_ULUUUULULUULUUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULUUULL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,187500000⟩,⟨625000000,687500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2f610c6171bc84c617b08630b18de426d62862b18426b4358a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULUUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨156250000,187500000⟩,⟨625000000,687500000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULULUULUUULU row0_ULUUUULULUULUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULUULUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨140625000,156250000⟩,⟨687500000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ec632c63190c6363196318c84c636319631b18ca6318cb98e6506f9cca140)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULUULUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨140625000,156250000⟩,⟨625000000,687500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2e10e7197c84c797887b18cb18c6426f39a140)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULUULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨140625000,156250000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULULUULUULUU row0_ULUUUULULUULUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULUULL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,140625000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1e73739a4288)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULUULUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULULUULUULU row0_ULUUUULULUULUULL

end HeunSpectralTrees.Finite.High.Generated
