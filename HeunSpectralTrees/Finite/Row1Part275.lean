module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLLULUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,156250000⟩,⟨562500000,625000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18f2f0e7197184f616b0871bcbde422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLLULUUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,156250000⟩,⟨562500000,625000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6e32e37190c636319635b18c84f617bc871bcb18de422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLLULUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨562500000,625000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULULLLULUUU row1_ULUUUULULULLLULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLLULUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨500000000,562500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610f617bc84d62862b18422e360631b426230b1858c2110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLLULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULULULLLULUU row1_ULUUUULULULLLULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLLULLU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨562500000,625000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2e610e3797bc84c616308630bd8422e36071b42630b1843d858c2110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLLULLL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨500000000,562500000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c6163084d686b1422e37a26b4315a110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLLULL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULULULLLULLU row1_ULUUUULULULLLULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLLUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULULULLLULU row1_ULUUUULULULLLULL

end HeunSpectralTrees.Finite.High.Generated
