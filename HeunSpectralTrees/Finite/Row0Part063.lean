module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLLUU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c2c56c62701702b0e710630163030b63131a831c0b5c18584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLLULUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨250000000,312500000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ec2c63794c6379631b1ca0c5630a630b18d8506c7630a62b1850631318a832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLLULUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨250000000,312500000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac50c617b084c686b1426c606342638132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLLULU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUUULLLULUU row0_ULUUUUULLLULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLLULLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨250000000,312500000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ac614c6163b0a0d62a62b1506c6a631d07138832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLLULLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨250000000,312500000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4c62a0e263106e71063432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLLULL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUUULLLULLU row0_ULUUUUULLLULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLLUL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUUULLLULU row0_ULUUUUULLLULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUUULLLU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUUULLLUU row0_ULUUUUULLLUL

end HeunSpectralTrees.Finite.High.Generated
