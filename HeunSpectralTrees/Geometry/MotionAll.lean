module

public import HeunSpectralTrees.Geometry.MotionStep
public import HeunSpectralTrees.Geometry.MotionJoin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Continuation through all finite arclength times -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ δ : ℝ → ℂ} {s x y r ρ : ℝ}
    {A B : Marked k → ℝ → ℂ} {U G : Marked k × ℂ → ℂ}

theorem MotionPatch.transport (h : MotionPatch p γ s r ρ U G)
    (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hx : x ∈ ball s r) (hy : y ∈ ball s r) (hxy : x ≤ y) (hM : MotionTo p γ x A) :
    MotionTo p γ y (appendMotion x A (chartFlow U G p γ (motionShift p γ x A U))) := by
  have hu := h.1.self_of_nhds hγ
  have hx' := (hu x hx).2.2.2.2.1
  refine hM.append hxy (hM.last.overlap hγ hk hm hM.positive hx') ?_
    (h.sample_step hγ hk hm hx hy hxy hM)
  intro t ht
  have ht' := hu t ((convex_ball s r).ordConnected.out hx hy ht)
  have hf : FlowAt p γ t U G (motionShift p γ x A U) (fun _ => 1) := by
    refine ⟨?_,?_,fun _ _ => rfl,?_,?_⟩
    · have h₀ : AnalyticAt ℂ U (p,A p x) := by
        rw [hM.base _ le_rfl]
        exact (hu x hx).2.1
      exact (h₀.comp (f := fun q => (q,A q x)) (analyticAt_id.prod hM.end_analytic)).sub
        analyticAt_const
    · rw [motionShift,hM.base _ le_rfl,sub_self]
    · filter_upwards [ht'.2.2.2.2.1] with q hq
      exact ⟨hq.1,hq.2.1,by rw [one_mul]; exact hq.2.2⟩
    · filter_upwards [(continuous_fst.tendsto (p,U (p,γ t))).eventually h.2,
        (continuous_snd.tendsto (p,U (p,γ t))).eventually (isOpen_ball.mem_nhds ht'.2.2.2.1)]
        with q hq hh
      exact ⟨(hq _ hh).1,(hq _ hh).2.1⟩
  exact hf.regular hγ hk hm ht'.1

theorem MotionStart.motion (h : MotionStart p U G)
    (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k) (hs : 0 < s) :
    ∃ A, MotionTo p γ s A ∧ StartsIn U G p γ A := by
  refine propagate_samples (P := fun t => ∃ A, MotionTo p γ t A ∧ StartsIn U G p γ A)
    (h.first hγ hk hm) ?_ hs
  intro t ht
  obtain ⟨V,W,r,ρ,hr,_,hh⟩ := regular_window hγ hk hm ht
  have h' : MotionPatch p γ t r ρ V W := hh
  refine ⟨r,hr,?_⟩
  rintro x hx y hy hxy ⟨A,hA,h₀⟩
  refine ⟨_,h'.transport hγ hk hm hx hy hxy hA,?_⟩
  filter_upwards [h₀,(continuous_snd.tendsto (p,(0:ℝ))).eventually
    (Iio_mem_nhds hA.positive)] with q hq hq'
  simpa only [appendMotion,ite_eq_left (show q.2 < x from hq')] using hq

theorem motion_to (hk : 0 < k) (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hq : (rootPolynomial p.1).eval p.2 ≠ 0) :
    ∃ U G, ∀ γ, RayAt p γ → ∀ s > 0, ∃ A, MotionTo p γ s A ∧ StartsIn U G p γ A := by
  obtain ⟨U,G,h₀,h₁,h₂,h₃⟩ := cone_patch hk hq
  have h : MotionStart p U G := ⟨h₀,h₁,h₂,h₃⟩
  exact ⟨U,G,fun _ hγ _ hs => h.motion hγ hk hm hs⟩

end HeunSpectralTrees.Geometry
