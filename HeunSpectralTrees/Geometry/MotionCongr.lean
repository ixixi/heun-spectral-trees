module

public import HeunSpectralTrees.Geometry.Motion
public import HeunSpectralTrees.Geometry.Meeting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Restriction and gluing of continued arcs -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ δ : ℝ → ℂ} {s x y r ρ : ℝ}
    {A B : Marked k → ℝ → ℂ} {U G : Marked k × ℂ → ℂ}

theorem MotionRegular.congr (h : MotionRegular p γ s A)
    (he : Function.uncurry A =ᶠ[𝓝 (p,s)] Function.uncurry B) :
    MotionRegular p γ s B := by
  have ht : ∀ᶠ q : Marked k × ℝ in 𝓝 (p,s), A q.1 =ᶠ[𝓝 q.2] B q.1 := by
    filter_upwards [eventually_eventually_nhds.mpr he] with q hq
    exact (((continuous_const (y := q.1)).prodMk continuous_id).tendsto q.2).eventually hq
  refine ⟨ht.self_of_nhds.symm.trans h.base_near,?_,
    h.velocity.congr_of_eventuallyEq (ht.mono fun _ hh => hh.deriv_eq.symm),?_⟩
  · filter_upwards [eventually_eventually_nhds.mpr he,ht,h.regular] with q hq ht' hr
    refine ⟨hr.1.congr_of_eventuallyEq (show Function.uncurry B =ᶠ[𝓝 q]
      Function.uncurry A from EventuallyEq.symm hq),
      hr.2.1.congr_of_eventuallyEq ht'.symm,?_⟩
    rw [← ht'.self_of_nhds,← ht'.deriv_eq]
    exact hr.2.2
  · have hl : Continuous (fun q : Marked k × ℝ × ℝ => (q.1,q.2.1)) := continuous_fst.prodMk continuous_snd.fst
    have hr : Continuous (fun q : Marked k × ℝ × ℝ => (q.1,q.2.2)) := continuous_fst.prodMk continuous_snd.snd
    filter_upwards [h.local_inj,(hl.tendsto (p,s,s)).eventually he,
      (hr.tendsto (p,s,s)).eventually he] with q hi h₁ h₂ hx
    exact hi (h₁.trans (hx.trans h₂.symm))

theorem StartsIn.disjoint (hγ : RayAt p γ) (hδ : RayAt p δ) (hne : γ ≠ δ)
    (hk : 0 < k) (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (h₁ : StartsIn U G p γ A) (h₂ : StartsIn U G p δ B) :
    ∀ᶠ q : Marked k × ℝ × ℝ in 𝓝 (p,(0:ℝ),(0:ℝ)),
      0 < q.2.1 → 0 < q.2.2 → A q.1 q.2.1 ≠ B q.1 q.2.2 := by
  have hl : Continuous (fun q : Marked k × ℝ × ℝ => (q.1,q.2.1)) := continuous_fst.prodMk continuous_snd.fst
  have hr : Continuous (fun q : Marked k × ℝ × ℝ => (q.1,q.2.2)) := continuous_fst.prodMk continuous_snd.snd
  filter_upwards [(hl.tendsto (p,0,0)).eventually h₁,(hr.tendsto (p,0,0)).eventually h₂]
    with q hh hi hx hy he
  have hu : U (p,γ q.2.1) = U (p,δ q.2.2) :=
    (hh.2.1.symm.trans (congrArg (fun z => U (q.1,z)) he)).trans hi.2.1
  exact hne (hγ.eq_of_meeting hδ hk (natDegree_rootPolynomial p.1) hm hx hy
    ((hh.2.2.symm.trans (congrArg (fun z => G (p,z)) hu)).trans hi.2.2))

theorem motion_continuous (h : ∀ t ∈ Icc 0 s, ∀ᶠ u in 𝓝 (p,t),
    ContinuousAt (Function.uncurry A) u)
    (h₀ : ∀ᶠ q in 𝓝 p, ∀ t ≤ (0:ℝ), A q t = q.2) :
    ∀ᶠ q in 𝓝 p, ContinuousOn (A q) (Iic s) := by
  have hh := isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun q t => ContinuousAt (Function.uncurry A) (q,t)) h
  filter_upwards [hh,h₀] with q hq hq' t ht
  rcases lt_or_ge t 0 with h'|h'
  · refine (continuousAt_const (y := q.2) |>.congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [Iio_mem_nhds h'] with x hx
    exact hq' _ (le_of_lt hx)
  · exact ((hq _ ⟨h',ht⟩).comp' (f := fun t => (q,t))
      ((continuous_const.prodMk continuous_id).continuousAt)).continuousWithinAt

end HeunSpectralTrees.Geometry
