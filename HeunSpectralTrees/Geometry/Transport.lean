module

public import HeunSpectralTrees.Geometry.Straight
public import HeunSpectralTrees.Geometry.NoTip
public import HeunSpectralTrees.Geometry.Directions
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Transport of the phase from infinity along the entire open ray -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t : ℂ} {γ : ℝ → ℂ} {s : ℝ}

/-- A chart line with a fixed velocity also has that velocity when
the time origin is shifted to any nearby point. -/
theorem line_velocity {P : ℂ → ℂ} {v : ℂ}
    (hc : Continuous γ)
    (hP : ∀ᶠ y in 𝓝 (γ s), IsFlatAt (density k Q t) P y)
    (hline : ∀ᶠ r in 𝓝 s, P (γ r) - P (γ s) = ((r-s:ℝ):ℂ) * v) :
    ∀ᶠ u in 𝓝 s, DifferentiableAt ℝ γ u ∧ deriv P (γ u) * deriv γ u = v := by
  filter_upwards [hc.continuousAt.eventually (eventually_eventually_nhds.mpr hP),
    eventually_eventually_nhds.mpr hline] with u hu h
  obtain ⟨hp,_,d,hd,he⟩ := hu.self_of_nhds
  have hn : d ≠ 0 := norm_pos_iff.mp (hp.trans_eq he.symm)
  have hd' : ∀ᶠ y in 𝓝 (γ u), DifferentiableAt ℂ P y := hu.mono fun _ hy => by
    obtain ⟨_,_,d',hd',_⟩ := hy
    exact hd'.differentiableAt
  have hh := velocity_of_flat (v := v) hc.continuousAt hd' hd hn (by
    filter_upwards [h] with r hr
    rw [show P (γ r) - P (γ u) = P (γ r) - P (γ s) - (P (γ u) - P (γ s)) by ring,
      hr,h.self_of_nhds,← sub_mul,← Complex.ofReal_sub,sub_sub_sub_cancel_right])
  exact ⟨hh.differentiableAt,by rw [hd.deriv,hh.deriv,mul_inv_cancel_left₀ hn]⟩

def rayPhase (k : ℕ) (Q : Polynomial ℂ) (t : ℂ) (γ : ℝ → ℂ) (s : ℝ) : ℂ :=
  (γ s-t) / Q.eval (γ s) * deriv γ s ^ k

theorem IsShortestRay.local_phase (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hs : 0 < s) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ᶠ u in 𝓝 s,
      DifferentiableAt ℝ γ u ∧ rayPhase k Q t γ u = v ^ k := by
  obtain ⟨ht,hq⟩ := hγ.regular hk hd hm hs
  obtain ⟨P,_,hP⟩ := regular_coordinate hk ht hq
  have hflat := hP.mono (fun _ h => h.1)
  obtain ⟨v,hv,hline⟩ := hγ.local_line hk hd hm hs hflat
  refine ⟨v,hv,?_⟩
  filter_upwards [line_velocity hγ.2.1 hflat hline,
    hγ.2.1.continuousAt.eventually hP] with u hu hu'
  exact ⟨hu.1,by rw [rayPhase,← hu'.2,← mul_pow,hu.2]⟩

theorem IsShortestRay.differentiableAt (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hs : 0 < s) :
    DifferentiableAt ℝ γ s := by
  obtain ⟨_,_,h⟩ := hγ.local_phase hk hd hm hs
  exact h.self_of_nhds.1

/-- The k-th power of the phase is locally constant and is fixed
by the normalization on the end. -/
theorem IsShortestRay.phase_eq_one (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hs : 0 < s) :
    rayPhase k Q t γ s = 1 := by
  have h (u : ℝ) (hu : 0 < u) : HasDerivAt (rayPhase k Q t γ) 0 u := by
    obtain ⟨v,_,hv⟩ := hγ.local_phase hk hd hm hu
    exact (hasDerivAt_const u (v ^ k)).congr_of_eventuallyEq (hv.mono fun _ h => h.2)
  obtain ⟨u,hu,hu',hvel⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (((hγ.escape hk hd hQ hm).eventually (eventually_gt_atTop (0:ℝ))).and
      (hγ.end_velocity hk hd hQ hm))).exists
  have hconst := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (show DifferentiableOn ℝ (rayPhase k Q t γ) (Ioi 0) from fun x hx =>
      (h x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (h x hx).deriv) hs hu
  rw [hconst,rayPhase,← endDifferential_pow hk hd t (norm_pos_iff.mp hu'),
    ← mul_pow,hvel.2,one_pow]

theorem IsShortestRay.arclength (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hs : 0 < s) :
    (γ s-t) * deriv γ s ^ k = Q.eval (γ s) := by
  have he := hγ.phase_eq_one hk hd hQ hm hs
  rw [rayPhase,div_mul_eq_mul_div,div_eq_one_iff_eq (hγ.regular hk hd hm hs).2] at he
  exact he

/-- A unit-speed solution with the end normalization has a discrete
departure direction whenever the secant and tangent limits agree. -/
theorem IsShortestRay.departure (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    {d : ℂ} (hsec : Tendsto (fun s => (γ s-t) / (‖γ s-t‖:ℂ)) (𝓝[>] 0) (𝓝 d))
    (htan : Tendsto (fun s => deriv γ s / (‖deriv γ s‖:ℂ)) (𝓝[>] 0) (𝓝 d)) :
    d ∈ departureDirections k (Q.eval t) := by
  have ht := hγ.2.1.continuousAt.continuousWithinAt (x := 0) (s := Ioi 0)
  rw [ContinuousWithinAt,hγ.1 0 le_rfl] at ht
  exact departure_of_arclength hq ht
    (Eventually.mono self_mem_nhdsWithin fun _ hs => hγ.arclength hk hd hQ hm hs) hsec htan

end HeunSpectralTrees.Geometry
