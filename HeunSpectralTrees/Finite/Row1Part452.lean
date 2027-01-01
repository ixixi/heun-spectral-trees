module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLLUULUU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6e32c70363194c703631963181b18c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLLUULUL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨62500000,93750000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c684c606b422c686311a6b43858c2110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLLUULU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨62500000,125000000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULLLLLUULUU row1_ULUUULLLLLUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLLUULL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨62500000,125000000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c7022c6302630b1a110c6a63536b15358c2982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLLUUL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLLLLUULU row1_ULUUULLLLLUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLLULUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨62500000,125000000⟩,⟨625000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ce063022c63990d6a6b50630b18531898c4432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLLULUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨62500000,125000000⟩,⟨500000000,625000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2c614c6278a0c6263506b53158c2832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLLULU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLLLLULUU row1_ULUUULLLLLULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLLULL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d4d630a0d7107131a832c61630a630b185063131a835a9ac614194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLLUL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLLLLULU row1_ULUUULLLLLULL

end HeunSpectralTrees.Finite.High.Generated
