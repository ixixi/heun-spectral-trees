module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULLUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18d0c563084e063422f61631bc8631bcb1c0d8c64263b1843185ec2114)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULLUL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c684c622c56308630b18d842634358a114)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULLU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULULUULUULLUU row0_ULULUULUULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULLLU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d0c563084c6363422c6171bc8631bcb18d8c642631b18c35adef2114)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULLLL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c684c7022d630a630bd850638d358c6814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULLL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULULUULUULLLU row0_ULULUULUULLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULUULL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULULUULUULLU row0_ULULUULUULLL

end HeunSpectralTrees.Finite.High.Generated
