module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULULUULUUUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c606c6162b630b1584c60703630b18431a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULUULUUUL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ec630d6b630b584c60636b43181a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULUULUUU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 0 row0_ULULULUULUUUU row0_ULULULUULUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULUULUULU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c2c610d6286c617106b432e2711713888630b9c4371318cb89c443185ce2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULUULUULL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ad0c686d6863032c616388630b184363cb1d8e431858c2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULUULUUL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row0_ULULULUULUULU row0_ULULULUULUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULUULUU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row0_ULULULUULUUU row0_ULULULUULUUL

end HeunSpectralTrees.Finite.High.Generated
