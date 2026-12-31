module

public import HeunSpectralTrees.Main.RaySecant
public import HeunSpectralTrees.Geometry.CircularOrder
public import HeunSpectralTrees.Geometry.TangentTurn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The time of a radial crossing and its limits -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Geometry Polynomial Set Filter Topology Metric Complex

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ : ℝ → ℂ} {a r : ℝ}

def crossingTime (γ : ℝ → ℂ) (t : ℂ) (r : ℝ) : ℝ :=
  Classical.epsilon (fun s => 0 < s ∧ ‖γ s - t‖ = r)

theorem escape_centered (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k) :
    Tendsto (fun s => ‖γ s-t‖) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [(hγ.escape hk hd hQ hm).eventually (eventually_ge_atTop (b+‖t‖))] with s hs
  exact (le_sub_iff_add_le.mpr hs).trans (norm_sub_norm_le _ _)

theorem crossing (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k)
    (hr : 0 < r) :
    0 < crossingTime γ t r ∧ ‖γ (crossingTime γ t r)-t‖ = r := by
  obtain ⟨s,hs,he⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((escape_centered hγ hk hd hQ hm).eventually (eventually_ge_atTop r))).exists
  have hc : Continuous (fun s => ‖γ s-t‖) := (hγ.2.1.sub continuous_const).norm
  obtain ⟨u,hu,h⟩ := intermediate_value_Icc hs hc.continuousOn
    (show r ∈ Icc ‖γ 0-t‖ ‖γ s-t‖ from ⟨by simpa [hγ.1 0 le_rfl] using hr.le,he⟩)
  apply Classical.epsilon_spec (p := fun s => 0 < s ∧ ‖γ s - t‖ = r)
  refine ⟨u,lt_of_le_of_ne hu.1 ?_,h⟩
  intro e
  have h₀ := hγ.1 u e.ge
  change ‖γ u-t‖ = r at h
  rw [h₀,sub_self,norm_zero] at h
  exact hr.ne h

theorem small_crossings (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k)
    {P : ℝ → Prop} (hp : ∀ᶠ s in 𝓝[>] 0, P s) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s, 0 < s → ‖γ s-t‖ = r → P s := by
  obtain ⟨a,ha,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff_ball.mp
    ((distanceTo_tendsto_zero hk hQ.ne_zero t t (hm t)).eventually (gt_mem_nhds ha))
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  intro s hs hh
  have h₁ : distanceTo k Q t t {γ s} < a := he _ (mem_ball_iff_norm.mpr (hh.trans_lt hr.2))
  rw [hγ.time hs.le] at h₁
  exact h ⟨hs,h₁⟩

theorem large_crossings (hγ : IsShortestRay k Q t γ)
    {P : ℝ → Prop} (hp : ∀ᶠ s in atTop, P s) :
    ∀ᶠ r in atTop, ∀ s, 0 < s → ‖γ s-t‖ = r → P s := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp hp
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := a)).exists_bound_of_continuousOn
    (show ContinuousOn (fun s => γ s-t) (Icc 0 a) from (hγ.2.1.sub continuous_const).continuousOn)
  filter_upwards [eventually_gt_atTop C] with r hr
  intro s hs hh
  exact ha s (le_of_not_ge fun h => hr.not_ge (hh ▸ hC s ⟨hs.le,h⟩))

theorem crossing_limit_tip (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k) :
    Tendsto (crossingTime γ t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_def.mpr fun u hu => ?_
  have h := small_crossings hγ hk hQ hm (P := fun s => s ∈ u) hu
  filter_upwards [h,self_mem_nhdsWithin] with r hr hr'
  exact hr _ (crossing hγ hk hd hQ hm hr').1 (crossing hγ hk hd hQ hm hr').2

theorem crossing_limit_end (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k) :
    Tendsto (crossingTime γ t) atTop atTop := by
  refine tendsto_def.mpr fun u hu => ?_
  have h := large_crossings hγ (P := fun s => s ∈ u) hu
  filter_upwards [h,eventually_gt_atTop 0] with r hr hr'
  exact hr _ (crossing hγ hk hd hQ hm hr').1 (crossing hγ hk hd hQ hm hr').2

end HeunSpectralTrees.Energy
