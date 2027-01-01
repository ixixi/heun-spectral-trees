module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULLU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨62500000,93750000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 1) (bits := 0x1)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULLLU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨62500000,93750000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 1) (bits := 0x1)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULLLLUUU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨78125000,93750000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1ce268c6227070b18531a832e399471b8d318831c658e329c622194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULLLLUUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨78125000,93750000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c622c713816c62173189c0b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULLLLUU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨78125000,93750000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUULLLLUUU row1_ULUUUULLUULLLLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULLLLUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨78125000,93750000⟩,⟨500000000,625000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1c6c6234f163188b4e24631b188d163d23188988c4604ca6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULLLLU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨78125000,93750000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUULLLLUU row1_ULUUUULLUULLLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULLLLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨62500000,78125000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 1) (bits := 0x1)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULLLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨62500000,93750000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULLUULLLLU row1_ULUUUULLUULLLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨62500000,93750000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUULLLU row1_ULUUUULLUULLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨62500000,93750000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUULLU row1_ULUUUULLUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUUUUUUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨117187500,125000000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0c684c686b426d6286b18426b18431858c2130)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUUUUUUUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨117187500,125000000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac606c6063434c686b426b4358a130)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUUUUUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨117187500,125000000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLULUUUUUUUUUU row1_ULUUUULLULUUUUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUUUUUUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨117187500,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c62b4e0630263031a130c7026303181363031a135a1ad0984)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULUUUUUUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨117187500,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLULUUUUUUUUU row1_ULUUUULLULUUUUUUUUL

end HeunSpectralTrees.Finite.High.Generated
