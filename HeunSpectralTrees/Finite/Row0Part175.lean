module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLLLLUUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c620c6a6b506e0630270318132e617388738b89c44363131a831a9ad4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLLLLUUL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac50c563106c62638132c626310630b9c4371318831898c4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLLLLUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULULLLLLUUU row0_ULUUUULULLLLLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLLLLUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2e2710c627116381318884e2616313888631388b818c098c4426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLLLLU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨125000000,156250000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULULLLLLUU row0_ULUUUULULLLLLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLLLLLUU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d686c6263132d628630b18436b4358a194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLLLLLUL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c0c606c7032c686b4363031a194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLLLLLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULULLLLLLUU row0_ULUUUULULLLLLLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLLLLLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec2c63790c63631971389b18c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLLLLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨125000000,156250000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULULLLLLLU row0_ULUUUULULLLLLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULULLLLL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨125000000,156250000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULULLLLLU row0_ULUUUULULLLLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨62500000,125000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 1) (bits := 0x1)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLUULUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨93750000,125000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 1) (bits := 0x1)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated
