module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULUUULUUU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ec2e0636394c6361634381b18ca0c63a631d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUUULUULU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c61634c5637030b15a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUUULUULL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c6c72e71063436303194c70630370319631318839c41b5c18c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUUULUUL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row0_ULULUUULUULU row0_ULULUUULUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUUULUU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULULUUULUUU row0_ULULUUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUUULUL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ec630c761631b1c84e07b1c22e062b1427016)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUUULU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUUULUU row0_ULULUUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUUULLUU : Verified 0 ⟨⟨900000000,975000000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ae0614c5631b0a0e27102)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUUULLUL : Verified 0 ⟨⟨900000000,975000000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ec2e0636394c63639630381b18ca0c7631a63b1818d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUUULLU : Verified 0 ⟨⟨900000000,975000000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULULUUULLUU row0_ULULUUULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUUULLL : Verified 0 ⟨⟨900000000,975000000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c74c630a0e7102e710616)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUUULL : Verified 0 ⟨⟨900000000,975000000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULULUUULLU row0_ULULUUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUUUL : Verified 0 ⟨⟨900000000,1050000000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULULUUULU row0_ULULUUULL

end HeunSpectralTrees.Finite.High.Generated
