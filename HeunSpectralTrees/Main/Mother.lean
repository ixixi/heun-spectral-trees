module

public import HeunSpectralTrees.Main.WeakMoments
public import HeunSpectralTrees.Periods.LogExterior
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp

/-! # Comparing potentials on the unbounded component of the joint complement -/
@[expose] public noncomputable section
namespace HeunSpectralTrees

open Polynomial Filter Topology Metric MeasureTheory Bornology Set

variable {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem cauchy_series {R : ℝ} (hR : 0 < R) (hμ : ∀ x ∈ μ.support, ‖x‖ ≤ R)
    {z : ℂ} (hz : R < ‖z‖) :
    HasSum (fun m : ℕ => (∫ x, x^m ∂μ) / z^(m+1)) (Selection.cauchy μ z) := by
  have hp := hR.trans hz
  have hr : R / ‖z‖ < 1 := (div_lt_one hp).mpr hz
  have hs : Summable (fun m : ℕ => (R / ‖z‖)^m / ‖z‖) :=
    (summable_geometric_of_lt_one (by positivity) hr).div_const _
  let F := fun (m : ℕ) (x : ℂ) => x^m / z^(m+1)
  have hf (m : ℕ) : AEStronglyMeasurable (F m) μ :=
    ((continuous_id.pow m).div_const _).aestronglyMeasurable
  have hbound (m : ℕ) : ∀ᵐ x ∂μ, ‖F m x‖ ≤ (R / ‖z‖)^m / ‖z‖ := by
    filter_upwards [Measure.support_mem_ae] with x hx
    dsimp only [F]
    rw [norm_div, norm_pow, norm_pow, pow_succ, div_pow, div_div]
    gcongr
    exact hμ x hx
  have hsum : ∀ᵐ x ∂μ, HasSum (fun m => F m x) (1/(z-x)) := by
    filter_upwards [Measure.support_mem_ae] with x hx
    have hc : ‖x/z‖ < 1 := by
      rw [norm_div, div_lt_one hp]
      exact (hμ x hx).trans_lt hz
    have h1 := (hasSum_geometric_of_norm_lt_one hc).div_const z
    have hne := norm_pos_iff.mp hp
    rw [show (1-x/z)⁻¹ / z = 1/(z-x) by
      rw [div_eq_mul_inv, ← mul_inv, sub_mul, one_mul, div_mul_cancel₀ _ hne, one_div]] at h1
    simpa only [F, pow_succ, div_pow, div_div] using h1
  have h := hasSum_integral_of_dominated_convergence
    (fun m _ => (R / ‖z‖)^m / ‖z‖) hf hbound (Eventually.of_forall fun _ => hs)
    (integrable_const _) hsum
  simpa only [Selection.cauchy, F, integral_div] using h

theorem cauchy_germ_of_moments (hμ : IsCompact μ.support) (hν : IsCompact ν.support)
    (h : ∀ m : ℕ, (∫ x, x^m ∂μ) = ∫ x, x^m ∂ν) :
    ∀ᶠ z in cobounded ℂ, Selection.cauchy μ z = Selection.cauchy ν z := by
  obtain ⟨R,hR⟩ := (hμ.union hν).exists_bound_of_continuousOn continuous_id.continuousOn
  let C := max R 1
  have hp : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [eventually_cobounded_le_norm (C+1)] with z hz
  have ht := (lt_add_one C).trans_le hz
  have h1 := cauchy_series (μ := μ) hp (fun x hx =>
    (hR x (Or.inl hx)).trans (le_max_left _ _)) ht
  have h2 := cauchy_series (μ := ν) hp (fun x hx =>
    (hR x (Or.inr hx)).trans (le_max_left _ _)) ht
  simp_rw [h] at h1
  exact h1.unique h2

theorem preconnected_exterior {R : ℝ} (hR : 0 < R) :
    IsPreconnected {x : ℂ | R < ‖x‖} := by
  let f : ℝ × ℂ → ℂ := fun p => p.1 • p.2
  have hf : Continuous f := continuous_fst.smul continuous_snd
  have h : f '' (Ioi R ×ˢ sphere (0:ℂ) 1) = {x : ℂ | R < ‖x‖} := by
    ext x
    constructor
    · rintro ⟨⟨r,y⟩,⟨hr,hy⟩,rfl⟩
      change R < r at hr
      change y ∈ sphere (0 : ℂ) 1 at hy
      rw [mem_sphere, dist_zero_right] at hy
      change R < ‖r • y‖
      rwa [norm_smul, hy, mul_one, Real.norm_of_nonneg (hR.trans hr).le]
    · intro hx
      have hp := hR.trans hx
      refine ⟨(‖x‖,‖x‖⁻¹ • x), ⟨hx,?_⟩, ?_⟩
      · change ‖x‖⁻¹ • x ∈ sphere (0:ℂ) 1
        rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ hp.ne']
      · exact smul_inv_smul₀ hp.ne' _
  rw [← h]
  exact (isPreconnected_Ioi.prod
    (isPreconnected_sphere (by simp) (0 : ℂ) 1)).image f hf.continuousOn

theorem compact_complement_of_unbounded_component {T : Set ℂ} (hc : IsCompact T) {z : ℂ}
    (hz : ¬ IsBounded (connectedComponentIn Tᶜ z)) :
    IsCompact (connectedComponentIn Tᶜ z)ᶜ := by
  obtain ⟨r,hr⟩ := hc.isBounded.exists_norm_le
  let R := max r 1
  have hp : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsub : {x : ℂ | R < ‖x‖} ⊆ Tᶜ :=
    fun x hx hx' => not_lt.mpr ((hr x hx').trans (le_max_left _ _)) hx
  have hex : ∃ x ∈ connectedComponentIn Tᶜ z, R < ‖x‖ := by
    by_contra! h
    exact hz (isBounded_iff_forall_norm_le.mpr ⟨R,h⟩)
  obtain ⟨x,hx,hxr⟩ := hex
  have h := (preconnected_exterior hp).subset_connectedComponentIn hxr hsub
  rw [← connectedComponentIn_eq hx] at h
  exact isCompact_iff_isClosed_bounded.mpr
    ⟨hc.isClosed.isOpen_compl.connectedComponentIn.isClosed_compl,
      isBounded_iff_forall_norm_le.mpr ⟨R,fun x hx => not_lt.mp (fun he => hx (h he))⟩⟩

theorem exterior_potential_eq_of_moments (hμ : IsCompact μ.support) (hν : IsCompact ν.support)
    (h : ∀ m : ℕ, (∫ x, x^m ∂μ) = ∫ x, x^m ∂ν)
    {z : ℂ} (hz : ¬ IsBounded (connectedComponentIn (μ.support ∪ ν.support)ᶜ z)) :
    Selection.logKernel μ z = Selection.logKernel ν z := by
  let T := μ.support ∪ ν.support
  let U := connectedComponentIn Tᶜ z
  have hs : T ⊆ Uᶜ := fun x hx hx' => connectedComponentIn_subset Tᶜ z hx' hx
  have hu : IsPreconnected Uᶜᶜ := by rw [compl_compl]; exact isPreconnected_connectedComponentIn
  have hm : z ∈ Tᶜ := by
    by_contra he
    apply hz
    change IsBounded (connectedComponentIn Tᶜ z)
    rw [connectedComponentIn_eq_empty he]
    exact isBounded_empty
  exact Periods.potential_eq_of_germ (compact_complement_of_unbounded_component (hμ.union hν) hz)
    hu (subset_union_left.trans hs) (subset_union_right.trans hs)
    (cauchy_germ_of_moments hμ hν h) z (fun h' => h' (mem_connectedComponentIn hm))

end HeunSpectralTrees
