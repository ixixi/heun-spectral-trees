module
public import HeunSpectralTrees.Phase.Velocity
public import Mathlib.Topology.Instances.AddCircle.Defs

/-! A periodic extension and the transfer of right derivatives across periods. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Velocity

open Set Real

theorem turn_pos : 0 < 2*π := mul_pos zero_lt_two pi_pos

def wrap (f : ℝ → ℝ) (z : ℝ) : ℝ := by
  letI : Fact (0 < 2*π) := ⟨turn_pos⟩
  exact AddCircle.liftIco (2*π) 0 f (z : AddCircle (2*π))

theorem wrap_period (f : ℝ → ℝ) : Function.Periodic (wrap f) (2*π) := by
  intro z
  unfold wrap
  rw [AddCircle.coe_add_period]

theorem wrap_cont {f : ℝ → ℝ} (hf : Continuous f) (he : f 0 = f (2*π)) :
    Continuous (wrap f) := by
  have : Fact (0 < 2*π) := ⟨turn_pos⟩
  exact (AddCircle.liftIco_zero_continuous he hf.continuousOn).comp
    (AddCircle.continuous_mk' _)

theorem wrap_apply {f : ℝ → ℝ} (he : f 0 = f (2*π)) {z : ℝ} (hz : z ∈ Icc 0 (2*π)) :
    wrap f z = f z := by
  have : Fact (0 < 2*π) := ⟨turn_pos⟩
  rcases hz.2.eq_or_lt with e|h
  · rw [e,← zero_add (2*π),wrap_period,zero_add,← he]
    exact AddCircle.liftIco_zero_coe_apply ⟨le_rfl,turn_pos⟩
  · exact AddCircle.liftIco_zero_coe_apply ⟨hz.1,h⟩

theorem shift_right {f : ℝ → ℝ} (hf : Function.Periodic f (2*π)) {q b : ℝ}
    (hd : ∀ z ∈ Ico 0 (2*π), ∃ d ∈ Icc (-q) b, HasDerivWithinAt f d (Ici z) z)
    (x : ℝ) : ∃ d ∈ Icc (-q) b, HasDerivWithinAt f d (Ici x) x := by
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico turn_pos x 0
  rw [zero_add,zsmul_eq_mul,sub_eq_add_neg,← neg_mul,← Int.cast_neg] at hn
  let w := ((-n:ℤ):ℝ)*(2*π)
  obtain ⟨d,hb,hh⟩ := hd (x+w) hn
  have he : HasDerivWithinAt (fun t : ℝ => t+w) 1 (Ici x) x :=
    ((hasDerivAt_id' x).add_const w).hasDerivWithinAt
  have hm : MapsTo (fun t : ℝ => t+w) (Ici x) (Ici (x+w)) :=
    fun _ hy => add_le_add_left hy _
  have e : f ∘ (fun t : ℝ => t+w) = f := funext (hf.int_mul (-n))
  have hu := hh.comp x he hm
  rw [e,mul_one] at hu
  exact ⟨d,hb,hu⟩

end HeunSpectralTrees.Velocity
