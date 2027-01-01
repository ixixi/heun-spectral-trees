module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULUUUUU : Verified 0 ⟨⟨825000000,900000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ec2c787014c78701631b58c3d8e0a0c57030a7030bd8c618c0506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULUUUULUU : Verified 0 ⟨⟨862500000,900000000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1cc2e2710c627116318d318884d6287b0b89e422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULUUUULUL : Verified 0 ⟨⟨862500000,900000000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d4c62a0c6363502c7a63116318d31e8862b15b1898c2c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULUUUULU : Verified 0 ⟨⟨862500000,900000000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULLUULUUUULUU row0_ULLUULUUUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULUUUULL : Verified 0 ⟨⟨825000000,862500000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac610d6286c687032e61713c8630b89c4363b18c358c2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULUUUUL : Verified 0 ⟨⟨825000000,900000000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULLUULUUUULU row0_ULLUULUUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULUUUU : Verified 0 ⟨⟨825000000,900000000⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULLUULUUUUU row0_ULLUULUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULUUUL : Verified 0 ⟨⟨825000000,900000000⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c636394c637963431a1b81c0ca0ea63185062b8a832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULLUULUUU : Verified 0 ⟨⟨825000000,900000000⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULLUULUUUU row0_ULLUULUUUL

end HeunSpectralTrees.Finite.High.Generated
