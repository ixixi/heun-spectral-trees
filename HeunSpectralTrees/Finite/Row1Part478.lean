module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULULUUUUU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e06c63034c70363181a2c63037031a1a703181b181ad0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULULUUUUL : Verified 1 ⟨⟨984374999,1020833333⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6e32c6363194c6363181a631b18c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULULUUUU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUULLULULUUUUU row1_ULUULLULULUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULULUUULU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨62500000,93750000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d684d70870b18422d6863181a70b18438dc6110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULULUUULL : Verified 1 ⟨⟨984374999,1020833333⟩,⟨62500000,93750000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c604c6063422c606b426b435c2110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULULUUUL : Verified 1 ⟨⟨984374999,1020833333⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUULLULULUUULU row1_ULUULLULULUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULULUUU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULUULLULULUUUU row1_ULUULLULULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULULUULU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨62500000,125000000⟩,⟨875000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c626318110e371a73189971b8d398c4c82)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULULUULL : Verified 1 ⟨⟨984374999,1020833333⟩,⟨62500000,125000000⟩,⟨750000000,875000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263110c6163ca63cb8dc6502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULULUUL : Verified 1 ⟨⟨984374999,1020833333⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row1_ULUULLULULUULU row1_ULUULLULULUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULULUU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULUULLULULUUU row1_ULUULLULULUUL

end HeunSpectralTrees.Finite.High.Generated
