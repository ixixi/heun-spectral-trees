module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULLLUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,312500000⟩,⟨625000000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec2c636390c63639731b18c84c76318631b15ac22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULLLUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,312500000⟩,⟨625000000,750000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ac56c61630b0c61630b7130b898584c636b5862b5b1858ac22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULLLUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,312500000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULUUULLLUUU row0_ULUUULUUULLLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULLLUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨250000000,312500000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c630d6b62b1584f638631b18c22c76308630b1de426343d8c6116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULLLU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨250000000,312500000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULUUULLLUU row0_ULUUULUUULLLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULLLLU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,312500000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec630c636b584c687b18c22d638630bd8427031e116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULLLLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨250000000,312500000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0d6384c63422e06342638116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULLLL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨250000000,312500000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULUUULLLLU row0_ULUUULUUULLLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULUUULLL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨250000000,312500000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULUUULLLU row0_ULUUULUUULLLL

end HeunSpectralTrees.Finite.High.Generated
