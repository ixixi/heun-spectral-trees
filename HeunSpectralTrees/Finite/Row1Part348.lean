module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULULLU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x1c471b026310b1ec05371b4385e1311c6e0588c637829a28)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULULLLUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨93750000,125000000⟩,⟨562500000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c622e26231116c5630a70b1850638d31e8b1c65c6c632832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULULLLUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨93750000,125000000⟩,⟨500000000,562500000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c44c46b026c686b8426b8431858c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULULLLU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUULULLLUU row1_ULUUUULLUULULLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULULLLLU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0d684c6863422e271170b18506b53189c4414)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULULLLLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x188c604e063022e71635063535a814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULULLLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUULULLLLU row1_ULUUUULLUULULLLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULULLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUULULLLU row1_ULUUUULLUULULLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULULL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUULULLU row1_ULUUUULLUULULLL

end HeunSpectralTrees.Finite.High.Generated
