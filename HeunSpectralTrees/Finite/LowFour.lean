module

import Mathlib.Order.Basic
public import HeunSpectralTrees.Finite.LowEnumeration
public import HeunSpectralTrees.Finite.Block17

@[expose] public section

namespace HeunSpectralTrees.Finite.Low

theorem table_four : audit 4 (orders 4) = ⟨3960,60256,3104,0,true⟩ := by
  rw [audit_split 4 4 (orders 4), show audit 4 ((orders 4).take 4) = _ from block_00]
  rw [audit_split 4 4 ((orders 4).drop 4), block_01, List.drop_drop]
  rw [audit_split 4 4 ((orders 4).drop 8), block_02, List.drop_drop]
  rw [audit_split 4 4 ((orders 4).drop 12), block_03, List.drop_drop]
  rw [audit_split 4 4 ((orders 4).drop 16), block_04, List.drop_drop]
  rw [audit_split 4 4 ((orders 4).drop 20), block_05, List.drop_drop]
  rw [audit_split 4 4 ((orders 4).drop 24), block_06, List.drop_drop]
  rw [audit_split 4 4 ((orders 4).drop 28), block_07, List.drop_drop]
  rw [audit_split 4 4 ((orders 4).drop 32), block_08, List.drop_drop]
  rw [audit_split 4 4 ((orders 4).drop 36), block_09, List.drop_drop]
  rw [audit_split 4 4 ((orders 4).drop 40), block_10, List.drop_drop]
  rw [audit_split 4 4 ((orders 4).drop 44), block_11, List.drop_drop]
  rw [audit_split 4 4 ((orders 4).drop 48), block_12, List.drop_drop]
  rw [audit_split 4 4 ((orders 4).drop 52), block_13, List.drop_drop]
  rw [audit_split 4 4 ((orders 4).drop 56), block_14, List.drop_drop]
  rw [audit_split 4 4 ((orders 4).drop 60), block_15, List.drop_drop]
  rw [audit_split 4 4 ((orders 4).drop 64), block_16, List.drop_drop]
  rw [audit_split 4 4 ((orders 4).drop 68), block_17, List.drop_drop]
  rw [List.drop_eq_nil_of_le (as := orders 4) (i := 72) order_count.2.le]
  rfl

end HeunSpectralTrees.Finite.Low
