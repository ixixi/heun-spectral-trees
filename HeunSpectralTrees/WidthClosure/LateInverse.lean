module

public import HeunSpectralTrees.WidthClosure.LateRatio
public import HeunSpectralTrees.Geometry.RayValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Late inverse positions and a real limiting product -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.WidthClosure
open Set Filter Topology Geometry Selection Metric Complex

variable {k : ℕ} {X : ℕ → Fin (k+1) → ℂ} {Y : Fin (k+1) → ℂ}
    {j : Fin (k+1)} {G : ℕ → ℝ → ℂ} {s r : ℝ}

theorem tail_bound (hk : 2 ≤ k) (hX : ∀ n, X n ∈ normalizedTies k)
    (hY : Tendsto X atTop (𝓝 Y)) (hr : ∀ n, RayAt (X n,(0:ℂ)) (G n))
    (hp : 0 < r) :
    ∃ R > 0, ∀ᶠ n in atTop, ∀ s > R, 1 < ‖G n s‖ ∧ (G n s)⁻¹ ∈ ball (0:ℂ) r := by
  obtain ⟨M,hM,h⟩ := bounded_roots hY
  refine ⟨4*M+1+r⁻¹,by positivity,?_⟩
  filter_upwards [h] with n hn t ht
  have hu := uniform_growth hk (hX n) (hr n) hn hM
    (show 0 ≤ t by linarith [inv_pos.mpr hp])
  have he := Real.add_one_le_exp t
  have hh : r⁻¹ < ‖G n t‖ := by linarith
  refine ⟨by linarith [inv_pos.mpr hp],?_⟩
  rw [mem_ball_zero_iff,norm_inv]
  simpa using (inv_lt_inv₀ ((inv_pos.mpr hp).trans hh) (inv_pos.mpr hp)).mpr hh

theorem real_product {u v a : ℂ} (h : v^k*(1-u*a) = 1) (hv : v.im = 0) :
    (u*a).im = 0 := by
  have hr : (v.re:ℂ) = v := Complex.ext rfl hv.symm
  rw [← hr,← Complex.ofReal_pow] at h
  have ht := congrArg Complex.im h
  have hn : v.re^k ≠ 0 := by
    intro hz
    rw [hz,ofReal_zero,zero_mul] at h
    exact zero_ne_one h
  rw [Complex.mul_im ((v.re^k:ℝ):ℂ),ofReal_re,ofReal_im,zero_mul,add_zero,
    sub_im,one_im,zero_sub] at ht
  exact neg_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hn)

theorem real_limit (hk : 2 ≤ k) (hX : ∀ n, X n ∈ normalizedTies k)
    (hY : Tendsto X atTop (𝓝 Y)) (hj : ∀ i, i ≠ j → Y i = 0) (hn : Y j ≠ 0)
    (hr : ∀ n, RayAt (X n,(0:ℂ)) (G n)) (hs : 0 < s)
    (ht : ∀ᶠ n in atTop, 1 < ‖G n s‖ ∧ (G n s)⁻¹ ∈ closedBall (0:ℂ) r) :
    ∃ u ∈ closedBall (0:ℂ) r, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => (G (φ n) s)⁻¹) atTop (𝓝 u) ∧ (u*Y j).im = 0 := by
  obtain ⟨hw,hi⟩ := late_ratio hk hX hY hj hn hr hs (ht.mono fun _ h => h.1)
  let f (n : ℕ) := ((G n s)⁻¹,departureRatio 0 (G n) s)
  have hc := (isCompact_closedBall (0:ℂ) r).prod (isCompact_closedBall (0:ℂ) 2)
  obtain ⟨⟨u,v⟩,h,φ,hφ,hl⟩ := hc.tendsto_subseq' (x := f)
    ((ht.and hw).mono fun n h => ⟨h.1.2,mem_closedBall_zero_iff.mpr h.2⟩).frequently
  have hu : Tendsto (fun n => (G (φ n) s)⁻¹) atTop (𝓝 u) := continuous_fst.continuousAt.tendsto.comp hl
  have hv : Tendsto (fun n => departureRatio 0 (G (φ n)) s) atTop (𝓝 v) := continuous_snd.continuousAt.tendsto.comp hl
  have hb := (continuous_prod k).continuousAt.tendsto.comp
    ((hY.comp hφ.tendsto_atTop).prodMk_nhds hu)
  have he : v^k*recipProd Y u = 1 := tendsto_nhds_unique_of_eventuallyEq
    ((hv.pow k).mul hb) tendsto_const_nhds
    (Eventually.of_forall fun n => ratio_product hk (hX (φ n)) (hr (φ n)) hs)
  rw [exceptional_prod hj] at he
  exact ⟨u,h.1,φ,hφ,hu,real_product he (tendsto_nhds_unique
    (continuous_im.continuousAt.tendsto.comp hv) (hi.comp hφ.tendsto_atTop))⟩

end HeunSpectralTrees.WidthClosure
