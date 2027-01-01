module

public import HeunSpectralTrees.LowContact.BankFull

@[expose] public section

/-! # Continuation of the real phase difference on the original ordered sheets -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low
variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i : Fin (k+1)}

theorem phase_one_constant {s : Set ℝ} {f : ℝ → ℝ} (hs : IsPreconnected s)
    (hf : ContinuousOn f s) (hp : ∀ t ∈ s, Phase 1 (f t)) {u v : ℝ}
    (hu : u ∈ s) (hv : v ∈ s) : f u = f v := by
  refine hs.induction₂ (fun x y => f x = f y) ?_
    (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hu hv
  intro x hx
  have ht : Tendsto (fun y => f x - f y) (𝓝[s] x) (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := f x)).sub (hf x hx)
  filter_upwards [eventually_mem_nhdsWithin,ht.eventually (Ioo_mem_nhds
    (show (-1:ℝ) < 0 by norm_num) zero_lt_one)] with y hy he
  have ha := ((hp x hx).div (hp y hy)).arg_eq he.1 he.2.le
  rw [div_one,Complex.arg_one] at ha
  exact sub_eq_zero.mp ((mul_eq_zero.mp ha.symm).resolve_left pi_pos.ne')

theorem regular_increment (hk : 1 < k) (i : Fin (k+1)) :
    extendedW (regular k) i - liftedW (regular k) i = 2 := by
  have he (j : Fin (k+1)) : rotationE (regular k) j = rotationE (regular k) 0 := by
    rw [rotationE,rotationE,normalized_formula,normalized_formula]
    congr 3
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    dsimp only
    rw [kernel_shift hk j ht.1.le]
  have hg := gap_regular k i
  rw [LowRadial.gap] at hg
  rw [extendedW,liftedW,liftedW,he (i+1),he i]
  have hh : ((k:ℝ)+1)*((regular k (i+1)).im-(regular k i).im +
      (if i=Fin.last k then 2*π else 0)) = 2*π := by
    rw [hg,mul_div_cancel₀ _ (by positivity)]
  split_ifs at hh ⊢ <;> field_simp <;> linarith

theorem successive_lifts (hk : 1 < k) {s : Set ℝ} (hs : IsPreconnected s)
    {q : ℝ → Fin (k+1) → ℂ} (hc : ContinuousOn q s)
    (hq : ∀ t ∈ s, Good (q t)) (hp : ∀ t ∈ s, Prescribed none (q t))
    {u : ℝ} (hu : u ∈ s) (hu₀ : q u = regular k) {v : ℝ} (hv : v ∈ s) (i : Fin (k+1)) :
    extendedW (q v) i - liftedW (q v) i = 2 := by
  let f := fun t => (extendedW (q t) i - liftedW (q t) i)/(k:ℝ) - 2/k
  have hl (j : Fin (k+1)) : ContinuousOn (fun t => liftedW (q t) j) s := by
    have he := (rotationE_cont hk j).comp hc (show MapsTo q s {P | Good P} from hq)
    exact (continuousOn_const.mul ((Complex.continuous_im.comp_continuousOn
      ((continuous_apply j).comp_continuousOn hc)).div_const _)).add he
  have hf : ContinuousOn f s :=
    (((((hl (i+1)).add continuousOn_const).sub (hl i)).div_const _).sub continuousOn_const)
  have hh (t : ℝ) (ht : t ∈ s) : Phase 1 (f t) := by
    have he := (extended_phase hk (hq t ht) i).div (lifted_phase hk (hq t ht) i)
    rw [← sub_div] at he
    have hz := he.div (required_phase (by omega) (hp t ht) i)
    rwa [div_self he.1] at hz
  have he := phase_one_constant hs hf hh hv hu
  unfold f at he
  rw [hu₀,regular_increment hk i] at he
  exact (div_left_inj' (show (k:ℝ) ≠ 0 by exact_mod_cast (show 0 < k by omega).ne')).mp
    (sub_left_inj.mp he)

end Broken
end HeunSpectralTrees.LowContact.Motion
