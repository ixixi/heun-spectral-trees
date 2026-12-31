module

public import HeunSpectralTrees.Periods.RayContinuation
public import HeunSpectralTrees.Periods.TipPatch
public import HeunSpectralTrees.Periods.EndBridgePeriod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # One fixed lift over an open neighbourhood of the marked point -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric Bornology
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ : ℝ → ℂ} {P : Marked k × ℂ → ℂ}

def IntegralBranch (k : ℕ) (Q : ℂ[X]) (t : ℂ) (γ : ℝ → ℂ) (A : ℂ → ℂ) : Prop :=
  ∃ (r R : ℝ) (G F : ℂ → ℂ) (n : ℤ), 0 < r ∧ r < R ∧ γ R ≠ 0 ∧
    (∃ ρ, TipPatch k Q t ρ F ∧ TipCut k t (γ r) (deriv γ r)⁻¹ (tipC k (γ r) G F) ρ F G) ∧
    (∃ ρ, terminalRadius k Q t ρ ∧ ‖(γ R)⁻¹‖ < ρ) ∧
    AnalyticAt ℂ (rayAction k Q t γ r R G F) t ∧ AnalyticAt ℂ (rayC k Q t γ r R G F) t ∧
    ∀ᶠ s in 𝓝 t, rayAction k Q t γ r R G F s = A s + n * (2 * Real.pi * I) ∧
      HasDerivAt A (-rayC k Q t γ r R G F s) s ∧
      pfOperator k Q (rayC k Q t γ r R G F) s = -1/((k:ℂ)-1) ∧
      tipY k (γ r) G F s 1 = shiftedLift k t s (rayArc γ r R) (rayLift γ r R) 0 ∧
      endY k Q (γ R)⁻¹ s 1 = shiftedLift k t s (rayArc γ r R) (rayLift γ r R) 1 ∧
      (∀ x ∈ Icc (0:ℝ) 1, Q.eval (rayArc γ r R x) *
        shiftedLift k t s (rayArc γ r R) (rayLift γ r R) x ^ k = rayArc γ r R x-s) ∧
      (∀ x ∈ Icc (0:ℝ) 1, Q.eval (tipZ k (γ r) s x) * tipY k (γ r) G F s x ^ k =
        tipZ k (γ r) s x-s) ∧
      (∀ x : ℝ, 0 < x → x ≤ 1 → Q.eval (endZ (γ R)⁻¹ x) *
        endY k Q (γ R)⁻¹ s x ^ k = endZ (γ R)⁻¹ x-s) ∧
      Tendsto (fun u : ℝ => (∫ x in (1:ℝ)..u,
          omegaDensity (endZ (γ R)⁻¹) (endY k Q (γ R)⁻¹ s) x) - endLog (γ R)⁻¹ u)
        (𝓝[>] 0) (𝓝 (endAction k Q (γ R)⁻¹ s))

theorem integral_branch (hγ : RayAt p γ) (hk : 2 ≤ k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (ht : (rootPolynomial p.1).eval p.2 ≠ 0)
    (h₀ : ∀ q, P (q,0) = 0)
    (hP : ∀ᶠ q in 𝓝 (p,(0:ℂ)), AnalyticAt ℂ P q ∧
      HasDerivAt (fun w ↦ P (q.1,w)) (dslope
        (Geometry.endFactor k (rootPolynomial q.1.1) q.1.2) 0 q.2) q.2) :
    ∀ᶠ R in atTop, ∀ B g, SelectedAction p γ P R B g →
      (∀ᶠ q in 𝓝 p, exp (B q + (R:ℂ)) = (endMap (fun z => P (q,z)) (g q)⁻¹)⁻¹) →
      IntegralBranch k (rootPolynomial p.1) p.2 γ (-(B ∘ markSlice p)) := by
  have hk' : 0 < k := by omega
  have hd := natDegree_rootPolynomial p.1
  have hQ := monic_rootPolynomial p.1
  obtain ⟨ρ,hρ,h⟩ := relative_action hk hQ hd ht
  let δ := min (1:ℝ) (ρ/2)
  have hδ : 0 < δ := lt_min zero_lt_one (half_pos hρ)
  obtain ⟨d,hd₀⟩ := terminalRadius_exists k hQ p.2
  have hw : Tendsto (fun R => (γ R)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_inv₀_cobounded'.comp (tendsto_norm_atTop_iff_cobounded.mp (hγ.escape hk' hd hQ hm))
  have hg : Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 p.2) := by
    rw [← hγ.1 0 le_rfl]
    exact hγ.2.1.continuousAt.continuousWithinAt
  filter_upwards [eventually_gt_atTop (0:ℝ),hw.eventually h,ray_end hγ hk' hd hQ hm,
    hw.eventually ((eventually_endRegion k hQ p.2).filter_mono nhdsWithin_le_nhds),
    hw.eventually (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) hd₀.1)),
    endSlice_lift hγ hk' hm hP,hw.eventually (normalized_terminal hk' h₀ hP)]
    with R hR hw' h₁ ht₁ hsize hchart hnorm B g hb he
  have his := sampleAction_of_history hγ hk hm ht hb.2.2.2.1
  have hr₀ : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 R := Ioo_mem_nhdsGT hR
  obtain ⟨r,hr',hs,hsmall,hr⟩ := (hr₀.and
    ((hg.eventually (closedBall_mem_nhds p.2 hρ)).and
      ((hg.eventually (ball_mem_nhds p.2 (half_pos (pow_pos hδ k)))).and (his ρ hρ)))).exists
  have hz₀ : rayArc γ r R 0 = γ r := by simp [rayArc,rayTime]
  have hz₁ : rayArc γ r R 1 = ((γ R)⁻¹)⁻¹ := by simp [rayArc,rayTime]
  have hy₁ : rayLift γ r R 1 = endY k (rootPolynomial p.1) (γ R)⁻¹ p.2 1 := by
    simpa [rayLift,rayTime] using h₁
  obtain ⟨hz,hy,hdz,hn,hc⟩ := rayArc_data hγ hk' hd hQ hm hr'.1 hr'.2.le
  obtain ⟨G,F,hF,hG,_,ha,hc',hj⟩ := hw' _ _ (hz₀ ▸ hs) hz₁ hy₁ hz hy hdz hn hc
  rw [dist_eq_norm] at hsmall
  have hpf := relative_pf (z := rayArc γ r R) (w := (γ R)⁻¹) hk hQ hd hρ hδ
    (min_le_left _ _) (min_le_right _ _) (hz₀ ▸ hs) (by rw [hz₀]; exact hsmall)
    (inv_ne_zero hchart.1) ht₁ hz₁ hz hy hdz
    (fun x hx => (rayArc_derivative hγ hk' hd hm hr'.1 hr'.2.le
        (Ioo_subset_Icc_self hx)).differentiableAt)
    hn hc hF hG hc' (hj.mono fun _ h => ⟨h.2.1,h.2.2.1⟩)
  rw [hz₀] at hG
  have hh := hr G F hF hG (by
    filter_upwards [hj] with s hs'
    simpa [rayArc,rayLift,rayTime,liftSpeed,shiftSpeed,shiftedLift,shiftFactor,invGap]
      using hs'.2.1) _ hchart.2
  obtain ⟨n,he'⟩ := action_from_sample hγ hk' hm hr'.1 hr'.2.le hchart.1 hb he hnorm ha hh
  have hinside : γ r ∈ ball p.2 ρ := by
    rw [mem_ball,dist_eq_norm]
    have hle := pow_le_of_le_one hδ.le (show δ ≤ 1 from min_le_left _ _) hk'.ne'
    have hle' : δ ≤ ρ/2 := min_le_right _ _
    linarith
  have hcut : TipCut k p.2 (γ r) (deriv γ r)⁻¹ (tipC k (γ r) G F) ρ F G := by
    refine ⟨(hγ.regular hk' hd hm hr'.1).1,hinside,hsmall,hG,?_,EventuallyEq.rfl⟩
    filter_upwards [hj] with s h₁'
    simpa [rayArc,rayLift,rayTime,shiftedLift,shiftFactor,invGap,tipY,tipZ] using h₁'.2.1
  rw [dist_zero_right] at hsize
  refine ⟨r,R,G,F,n,hr'.1,hr'.2,hchart.1,⟨ρ,⟨hρ,hF⟩,hcut⟩,⟨d,hd₀,hsize⟩,ha,hc',?_⟩
  filter_upwards [he'.eventually_nhds,hj,hpf] with s hs' hj' hp
  have H := hj'.1.sub_const (n * (2 * Real.pi * I))
  refine ⟨hs'.self_of_nhds,H.congr_of_eventuallyEq ?_,hp,?_⟩
  · filter_upwards [hs'] with w hw''
    exact (sub_eq_iff_eq_add.mpr hw'').symm
  rw [← hz₀]
  exact hj'.2

end HeunSpectralTrees.Periods
