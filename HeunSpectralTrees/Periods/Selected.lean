module

public import HeunSpectralTrees.Periods.Departure
public import HeunSpectralTrees.Periods.RelativePF
public import HeunSpectralTrees.Periods.EndExp
public import HeunSpectralTrees.Periods.TerminalEta
public import HeunSpectralTrees.Periods.DepartureEta
public import HeunSpectralTrees.Periods.MiddleEta
public import HeunSpectralTrees.Periods.RayDecay
import Mathlib.Tactic.Ring

/-! # The relative period carried by any shortest ray -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set Bornology
open scoped Topology

variable {k : ℕ} {t : ℂ} {Q : ℂ[X]} {γ : ℝ → ℂ}

def rayAction (k : ℕ) (Q : ℂ[X]) (t : ℂ) (γ : ℝ → ℂ) (r R : ℝ) (G F : ℂ → ℂ) :=
  relativeAction k Q t (γ R)⁻¹ (rayArc γ r R) (rayLift γ r R) G F

def rayC (k : ℕ) (Q : ℂ[X]) (t : ℂ) (γ : ℝ → ℂ) (r R : ℝ) (G F : ℂ → ℂ) :=
  relativeC k Q t (γ R)⁻¹ (rayArc γ r R) (rayLift γ r R) G F

/-- The two truncation times can be chosen independently of the analytic
factors. No terminal phase, regularity, or action input is required. -/
theorem shortest_action_phase (hγ : Geometry.IsShortestRay k Q t γ)
    (hk : 2 ≤ k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ht : Q.eval t ≠ 0) :
    ∀ᶠ (r : ℝ) in 𝓝[>] 0, ∀ᶠ R in atTop,
      ∃ G F : ℂ → ℂ, AnalyticAt ℂ (rayAction k Q t γ r R G F) t ∧
        AnalyticAt ℂ (rayC k Q t γ r R G F) t ∧
        -(rayAction k Q t γ r R G F t).re = Geometry.metricHeight k Q t ∧
        rayC k Q t γ r R G F t = (k:ℂ)⁻¹ * Selection.rayMoment γ t ∧
        Complex.exp (-rayAction k Q t γ r R G F t) = Geometry.terminalCoefficient γ ∧
        ∀ᶠ s in 𝓝 t, pfOperator k Q (rayC k Q t γ r R G F) s = -1/((k:ℂ)-1) ∧
          HasDerivAt (rayAction k Q t γ r R G F) (-rayC k Q t γ r R G F s) s ∧
          tipY k (γ r) G F s 1 = shiftedLift k t s (rayArc γ r R) (rayLift γ r R) 0 ∧
          endY k Q (γ R)⁻¹ s 1 = shiftedLift k t s (rayArc γ r R) (rayLift γ r R) 1 := by
  have hk' : 0 < k := by omega
  have hi := ray_moment_at_tip_integrable hγ hk' hd hQ hm ht
  obtain ⟨ρ,hρ,h⟩ := relative_action hk hQ hd ht
  let δ := min (1:ℝ) (ρ/2)
  have hδ : 0 < δ := lt_min zero_lt_one (half_pos hρ)
  have he := tendsto_norm_atTop_iff_cobounded.mp (hγ.escape hk' hd hQ hm)
  have hw : Tendsto (fun R => (γ R)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_inv₀_cobounded'.comp he
  have h₀ : Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 t) := by
    rw [← hγ.1 0 le_rfl]
    exact hγ.2.1.continuousAt.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin,h₀.eventually (closedBall_mem_nhds t hρ),
    departure_action hγ hk' hd hQ hm hρ,departure_eta hγ hk' hd hQ hm hρ hi,
    h₀.eventually (ball_mem_nhds t (half_pos (pow_pos hδ k)))]
    with r hr hs ht' he₀ hsmall
  filter_upwards [eventually_ge_atTop r,hw.eventually h,ray_end hγ hk' hd hQ hm,
    he.eventually (terminal_height hk' hd hQ t),hγ.eventually_height hk' hd hQ hm,
    terminal_eta hγ hk' hd hQ hm hi,ray_end_exp hγ hk' hd hQ hm,
    hw.eventually ((eventually_endRegion k hQ t).filter_mono nhdsWithin_le_nhds),
    hw.eventually self_mem_nhdsWithin] with R hR hw' h₁ h₂ h₃ he₁ hp₁ ht₁ hne
  have hz₀ : rayArc γ r R 0 = γ r := by simp [rayArc,rayTime]
  have hz₁ : rayArc γ r R 1 = ((γ R)⁻¹)⁻¹ := by simp [rayArc,rayTime]
  have hy₁ : rayLift γ r R 1 = endY k Q (γ R)⁻¹ t 1 := by simpa [rayLift,rayTime] using h₁
  obtain ⟨hz,hy,hdz,hn,hc⟩ := rayArc_data hγ hk' hd hQ hm hr hR
  obtain ⟨G,F,hF,hG,hv,ha,hc',hg⟩ :=
    hw' _ _ (hz₀ ▸ hs) hz₁ hy₁ hz hy hdz hn hc
  have ht₀ := ht' G F hF (by simpa [rayArc,rayLift,rayTime] using hv)
  refine ⟨G,F,ha,hc',?_,?_,?_,?_⟩
  · rw [rayAction,relativeAction,hz₀,ht₀,rayArc_action hγ hk' hd hQ hm hr hR,
      Complex.add_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re,h₂,h₃.2]
    ring
  · have hv' := he₀ G F hF (by simpa [rayArc,rayLift,rayTime] using hv)
    have hi' := hi.mono_set (Ioi_subset_Ioi (le_of_lt hr))
    have hi'' := hi'.mono_set (Ioi_subset_Ioi hR)
    rw [rayC,relativeC,hz₀,hv',middle_eta hγ hk' hd hQ hm hr hR,he₁,
      ← mul_add,← mul_add,add_assoc,intervalIntegral.integral_interval_add_Ioi hi' hi'',
      intervalIntegral.integral_interval_add_Ioi hi hi',Selection.rayMoment]
  · rw [rayAction,relativeAction,hz₀,ht₀,rayArc_action hγ hk' hd hQ hm hr hR,← hp₁]
    push_cast
    ring_nf
  · rw [dist_eq_norm] at hsmall
    have hpf := relative_pf (z := rayArc γ r R) (w := (γ R)⁻¹) hk hQ hd hρ hδ (min_le_left _ _) (min_le_right _ _)
      (hz₀ ▸ hs) (by rw [hz₀]; exact hsmall) hne ht₁ hz₁ hz hy hdz
      (fun x hx => (rayArc_derivative hγ hk' hd hm hr hR (Ioo_subset_Icc_self hx)).differentiableAt)
      hn hc hF hG hc' (hg.mono fun _ h => ⟨h.2.1,h.2.2.1⟩)
    filter_upwards [hg,hpf] with s hu hp
    rw [← hz₀]
    exact ⟨hp,hu.1,hu.2.1,hu.2.2.1⟩

theorem shortest_action_pf (hγ : Geometry.IsShortestRay k Q t γ)
    (hk : 2 ≤ k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ht : Q.eval t ≠ 0) :
    ∀ᶠ (r : ℝ) in 𝓝[>] 0, ∀ᶠ R in atTop,
      ∃ G F : ℂ → ℂ, AnalyticAt ℂ (rayAction k Q t γ r R G F) t ∧
        AnalyticAt ℂ (rayC k Q t γ r R G F) t ∧
        -(rayAction k Q t γ r R G F t).re = Geometry.metricHeight k Q t ∧
        rayC k Q t γ r R G F t = (k:ℂ)⁻¹ * Selection.rayMoment γ t ∧
        ∀ᶠ s in 𝓝 t, pfOperator k Q (rayC k Q t γ r R G F) s = -1/((k:ℂ)-1) ∧
          HasDerivAt (rayAction k Q t γ r R G F) (-rayC k Q t γ r R G F s) s ∧
          tipY k (γ r) G F s 1 = shiftedLift k t s (rayArc γ r R) (rayLift γ r R) 0 ∧
          endY k Q (γ R)⁻¹ s 1 = shiftedLift k t s (rayArc γ r R) (rayLift γ r R) 1 := by
  filter_upwards [shortest_action_phase hγ hk hd hQ hm ht] with r hr
  filter_upwards [hr] with R hR
  obtain ⟨G,F,ha,hb,hc,hd',_,hp⟩ := hR
  exact ⟨G,F,ha,hb,hc,hd',hp⟩

theorem shortest_action (hγ : Geometry.IsShortestRay k Q t γ)
    (hk : 2 ≤ k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ht : Q.eval t ≠ 0) :
    ∀ᶠ (r : ℝ) in 𝓝[>] 0, ∀ᶠ R in atTop,
      ∃ G F : ℂ → ℂ, AnalyticAt ℂ (rayAction k Q t γ r R G F) t ∧
        AnalyticAt ℂ (rayC k Q t γ r R G F) t ∧
        -(rayAction k Q t γ r R G F t).re = Geometry.metricHeight k Q t ∧
        rayC k Q t γ r R G F t = (k:ℂ)⁻¹ * Selection.rayMoment γ t ∧
        ∀ᶠ s in 𝓝 t, HasDerivAt (rayAction k Q t γ r R G F) (-rayC k Q t γ r R G F s) s ∧
          tipY k (γ r) G F s 1 = shiftedLift k t s (rayArc γ r R) (rayLift γ r R) 0 ∧
          endY k Q (γ R)⁻¹ s 1 = shiftedLift k t s (rayArc γ r R) (rayLift γ r R) 1 := by
  filter_upwards [shortest_action_pf hγ hk hd hQ hm ht] with r hr
  filter_upwards [hr] with R hR
  obtain ⟨G,F,ha,hb,hc,hd',hp⟩ := hR
  exact ⟨G,F,ha,hb,hc,hd',hp.mono fun _ h => h.2⟩

end HeunSpectralTrees.Periods
