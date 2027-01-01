module

public import HeunSpectralTrees.Finite.Row5Part000
public import HeunSpectralTrees.Finite.Row5Part001
public import HeunSpectralTrees.Finite.Row5Part002
public import HeunSpectralTrees.Finite.Row5Part003
public import HeunSpectralTrees.Finite.Row5Part004
public import HeunSpectralTrees.Finite.Row5Part005
public import HeunSpectralTrees.Finite.Row5Part006
public import HeunSpectralTrees.Finite.Row5Part007
public import HeunSpectralTrees.Finite.Row5Part008
public import HeunSpectralTrees.Finite.Row5Part009

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row5_UUULL : Verified 5 ⟨⟨773437500,1031250000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row5_UUULLU row5_UUULLL

set_option maxHeartbeats 20000000 in
theorem row5_UUUL : Verified 5 ⟨⟨773437500,1031250000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row5_UUULU row5_UUULL

set_option maxHeartbeats 20000000 in
theorem row5_UUU : Verified 5 ⟨⟨773437500,1031250000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 3 row5_UUUU row5_UUUL

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULU : Verified 5 ⟨⟨902343750,1031250000⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row5_UULUUULUU row5_UULUUULUL

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULL : Verified 5 ⟨⟨902343750,1031250000⟩,⟨0,125000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row5_UULUUULLU row5_UULUUULLL

set_option maxHeartbeats 20000000 in
theorem row5_UULUUUL : Verified 5 ⟨⟨902343750,1031250000⟩,⟨0,250000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row5_UULUUULU row5_UULUUULL

set_option maxHeartbeats 20000000 in
theorem row5_UULUUU : Verified 5 ⟨⟨902343750,1031250000⟩,⟨0,500000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row5_UULUUUU row5_UULUUUL

set_option maxHeartbeats 20000000 in
theorem row5_UULUULL : Verified 5 ⟨⟨902343750,1031250000⟩,⟨0,250000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 0 row5_UULUULLU row5_UULUULLL

set_option maxHeartbeats 20000000 in
theorem row5_UULUUL : Verified 5 ⟨⟨902343750,1031250000⟩,⟨0,500000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row5_UULUULU row5_UULUULL

set_option maxHeartbeats 20000000 in
theorem row5_UULUU : Verified 5 ⟨⟨902343750,1031250000⟩,⟨0,500000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 3 row5_UULUUU row5_UULUUL

set_option maxHeartbeats 20000000 in
theorem row5_UULU : Verified 5 ⟨⟨773437500,1031250000⟩,⟨0,500000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 0 row5_UULUU row5_UULUL

set_option maxHeartbeats 20000000 in
theorem row5_UUL : Verified 5 ⟨⟨773437500,1031250000⟩,⟨0,500000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 2 row5_UULU row5_UULL

set_option maxHeartbeats 20000000 in
theorem row5_UU : Verified 5 ⟨⟨773437500,1031250000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row5_UUU row5_UUL

set_option maxHeartbeats 20000000 in
theorem row5_U : Verified 5 ⟨⟨515625000,1031250000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 0 row5_UU row5_UL

set_option maxHeartbeats 20000000 in
theorem row5_root : Verified 5 (constants 5).initial := by
  rw [show (constants 5).initial = ⟨⟨0,1031250000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ by decide +kernel]
  exact Verified.join 0 row5_U row5_L

end HeunSpectralTrees.Finite.High.Generated
