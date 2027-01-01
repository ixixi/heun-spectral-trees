module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLUUUU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c604c63022e27116e06b427035a11631388b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLUUULUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ec70c6163630b184c7638630b1b1858c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLUUULULU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0e22c616c630a630b0e1630a63180b630b185318c0582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLUUULULL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨625000000,750000000⟩,⟨750000000,875000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c6d630c6163630b582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLUUULUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 2 row0_UUULULLLUUULULU row0_UUULULLLUUULULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLUUULU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row0_UUULULLLUUULUU row0_UUULULLLUUULUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLUUULLU : Verified 0 ⟨⟨975000000,1012500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1af0d6370b184c7638630b1b1858c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLUUULLL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c630e16370b182c701630b63180b18586303188b185b858c298e02c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLUUULL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row0_UUULULLLUUULLU row0_UUULULLLUUULLL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLUUUL : Verified 0 ⟨⟨975000000,1050000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row0_UUULULLLUUULU row0_UUULULLLUUULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLLUUU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row0_UUULULLLUUUU row0_UUULULLLUUUL

end HeunSpectralTrees.Finite.High.Generated
