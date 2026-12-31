module

public import HeunSpectralTrees.Geometry.MotionInitial
public import HeunSpectralTrees.Geometry.MotionOverlap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transport of the final arclength sample along the continued curve -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ δ : ℝ → ℂ} {s x y r ρ : ℝ}
    {A B : Marked k → ℝ → ℂ} {U G : Marked k × ℂ → ℂ}

def MotionPatch (p : Marked k) (γ : ℝ → ℂ) (s r ρ : ℝ) (U G : Marked k × ℂ → ℂ) : Prop :=
      (∀ᶠ q in 𝓝 (p,γ), RayAt q.1 q.2 → ∀ t ∈ ball s r,
        0 < t ∧ AnalyticAt ℂ U (q.1,q.2 t) ∧ G (q.1,U (q.1,q.2 t)) = q.2 t ∧
        U (q.1,q.2 t) ∈ ball (0:ℂ) ρ ∧
        (∀ᶠ u in 𝓝 (q.1,q.2 t), G (u.1,U u) = u.2 ∧ AnalyticAt ℂ U u ∧
          deriv (fun w => U (u.1,w)) u.2^k = (u.2-u.1.2)/(rootPolynomial u.1.1).eval u.2) ∧
        deriv (fun z => U (q.1,z)) (q.2 t)^k =
          (q.2 t-q.1.2)/(rootPolynomial q.1.1).eval (q.2 t)) ∧
      ∀ᶠ q in 𝓝 p, ∀ z ∈ ball (0:ℂ) ρ, AnalyticAt ℂ G (q,z) ∧ U (q,G (q,z)) = z ∧
        density k (rootPolynomial q.1) q.2 (G (q,z)) * ‖deriv (fun w => G (q,w)) z‖ = 1

set_option maxHeartbeats 450000 in
theorem MotionPatch.sample_step (h : MotionPatch p γ s r ρ U G)
    (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hx : x ∈ ball s r) (hy : y ∈ ball s r) (hxy : x ≤ y) (hM : MotionTo p γ x A) :
    MotionSample p γ y (fun q => chartFlow U G p γ (motionShift p γ x A U) q y) := by
  obtain ⟨hU,hG⟩ := h
  let f := fun q => A q x
  have hf : AnalyticAt ℂ f p := hM.end_analytic
  have h₀ : f p = γ x := hM.base x le_rfl
  have hprev := hM.end_sample
  have hcost := hM.cost
  have hsample := hM.nearby
  have hX := hU.self_of_nhds hγ x hx
  have hY := hU.self_of_nhds hγ y hy
  let Y := fun t (q : Marked k × (ℝ → ℂ)) => U (q.1,q.2 t)
  let w := Y y (p,γ)-Y x (p,γ)
  let a := fun q => U (q,f q)
  let b := fun q => a q+w
  have ha : a p = U (p,γ x) := by simp [a,h₀]
  have hb : b p = U (p,γ y) := by simp [b,ha,w,Y]
  have hua : AnalyticAt ℂ U (p,f p) := by rw [h₀]; exact hX.2.1
  have hfa : AnalyticAt ℂ a p := hua.comp (f := fun q => (q,f q)) (analyticAt_id.prod hf)
  have hfb : AnalyticAt ℂ b p := hfa.add analyticAt_const
  have hg : AnalyticAt ℂ G (p,b p) := (hG.self_of_nhds (b p) (by rw [hb]; exact hY.2.2.2.1)).1
  have hu : ∀ᶠ q in 𝓝 p, ∀ z, (rootPolynomial q.1).rootMultiplicity z < k :=
    (continuous_fst.tendsto p).eventually (eventually_multiplicity_lt hm)
  have hpow : ∀ᶠ q in 𝓝 (p,γ), RayAt q.1 q.2 →
      (Y y q - Y x q)^k = ((y-x:ℝ):ℂ)^k := by
    filter_upwards [hU,(continuous_fst.tendsto (p,γ)).eventually hu] with q h hq hδ
    refine hδ.flat_power (U := fun z => U (q.1,z)) hk (natDegree_rootPolynomial q.1.1)
      (monic_rootPolynomial q.1.1) hq ?_ hx hy
    intro t ht
    obtain ⟨h₁,h₂,_,_,_,h₃⟩ := h hδ t ht
    exact ⟨h₁,analytic_at_slice h₂,h₃⟩
  have hw : ‖w‖ = y-x := by
    apply (pow_left_inj₀ (norm_nonneg _) (sub_nonneg.mpr hxy) hk.ne').mp
    have hh : w^k = ((y-x:ℝ):ℂ)^k := hpow.self_of_nhds hγ
    rw [← norm_pow,hh,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hxy)]
  have hnext : G (p,b p) = γ y := by rw [hb]; exact hY.2.2.1
  have hga : AnalyticAt ℂ (fun q => G (q,b q)) p :=
    hg.comp (f := fun q => (q,b q)) (analyticAt_id.prod hfb)
  have hbρ : b p ∈ ball (0:ℂ) ρ := by rw [hb]; exact hY.2.2.2.1
  have eq : (fun q => chartFlow U G p γ (motionShift p γ x A U) q y) =
      fun q => G (q,b q) := by
    funext q
    unfold chartFlow motionShift b a w
    simp only [Y,f]
    congr 2
    ring
  rw [eq]
  refine ⟨hga,hnext,?_,?_,?_⟩
  · refine SampleHistory.step (U := U) hprev hX.1 hxy hf h₀ hga hnext ?_ ?_
    · intro t ht
      have hs' : t ∈ ball s r := (convex_ball s r).ordConnected.out hx hy ht
      exact (hU.self_of_nhds hγ t hs').2.2.2.2.1.mono (fun _ h => h.2)
    · filter_upwards [hG,hfb.continuousAt.eventually (isOpen_ball.mem_nhds hbρ)] with q hq hq'
      have h₁ := (hq _ hq').2.1
      change U (q,G (q,b q)) - a q = w
      rw [h₁]
      simp [b]
  · have ht := (continuousAt_id.prodMk_nhds hf.continuousAt)
    change Tendsto (fun q => (q,f q)) (𝓝 p) (𝓝 (p,f p)) at ht
    rw [h₀] at ht
    have h₁ : a p ∈ ball (0:ℂ) ρ := by rw [ha]; exact hX.2.2.2.1
    filter_upwards [hu,hG,hcost,ht.eventually hX.2.2.2.2.1,
      hfa.continuousAt.eventually (isOpen_ball.mem_nhds h₁),
      hfb.continuousAt.eventually (isOpen_ball.mem_nhds hbρ)] with q hq hG' hc ht' ha' hb'
    have hd := flat_inverse_chord (G := fun z => G (q,z)) (Q := rootPolynomial q.1)
      (t := q.2) (k := k) ha' hb'
      (fun z hz => ⟨analytic_at_slice (hG' z hz).1,(hG' z hz).2.2⟩)
    change distanceTo k (rootPolynomial q.1) q.2 (G (q,a q)) {G (q,b q)} ≤ ‖b q-a q‖ at hd
    have ht' : G (q,a q) = f q := ht'.1
    rw [ht',show b q-a q = w by simp [b],hw] at hd
    exact (distanceTo_triangle hk (natDegree_rootPolynomial q.1) hq q.2 q.2 (f q)
      (G (q,b q))).trans (by linarith)
  · have hv (t : ℝ) (ht : t ∈ ball s r) : ContinuousAt (Y t) (p,γ) :=
      (hU.self_of_nhds hγ t ht).2.1.continuousAt.comp'
        (f := fun q : Marked k × (ℝ → ℂ) => (q.1,q.2 t))
        (continuous_fst.prodMk ((continuous_apply t).comp continuous_snd)).continuousAt
    have hw' := eventually_one_power hk (w := ((y-x:ℝ):ℂ)^k) ((hv y hy).sub (hv x hx)).tendsto
    filter_upwards [hU,hpow,hsample,hw'] with q hq he h he' hδ
    have hstep : Y y q - Y x q = w := he' (he hδ)
    have hax : Y x q = a q.1 := by unfold Y a; rw [h hδ]
    have hby : b q.1 = U (q.1,q.2 y) := by
      change a q.1+w = Y y q
      rw [← hax,← hstep]; ring
    rw [hby]
    exact (hq hδ y hy).2.2.1.symm

end HeunSpectralTrees.Geometry
