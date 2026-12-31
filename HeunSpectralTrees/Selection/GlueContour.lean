module

public import HeunSpectralTrees.Selection.GlueHoles
import Mathlib.Tactic.Ring

/-!
# Compact contour increments and their independence of the path
-/

@[expose] public noncomputable section

open Filter Topology Set Metric Bornology MeasureTheory

namespace HeunSpectralTrees.Selection

variable {K U : Set ℂ} {f F p : ℂ → ℂ} {x y z a b : ℂ}

def contourIncrement (U : Set ℂ) (f : ℂ → ℂ) (x y a : ℂ) : Prop :=
  ∃ K ⊆ U, IsCompact K ∧ x ∈ K ∧ y ∈ K ∧ ∃ F : ℂ → ℂ,
    Tendsto F (cobounded ℂ) (𝓝 0) ∧
    (∀ z ∉ K, HasDerivAt F (1/(z-x) - 1/(z-y)) z) ∧
    ∀ p : ℂ → ℂ, HasCompactSupport p → ContDiff ℝ 1 p →
      (∀ x ∈ K, p =ᶠ[𝓝 x] f) →
      (∫ z, F z * complexBar p z) = -((2*Real.pi:ℝ):ℂ)*a

theorem bar_eq_near (h : AnalyticAt ℂ f x) (he : p =ᶠ[𝓝 x] f) :
    ∀ᶠ y in 𝓝 x, complexBar p y = 0 := by
  filter_upwards [h.eventually_analyticAt,he.eventuallyEq_nhds] with y hy he'
  exact complexBar_holomorphic (hy.differentiableAt.congr_of_eventuallyEq he')

theorem contour_test_integrable (hd : ∀ z ∉ K, ContinuousAt F z)
    (hf : AnalyticOnNhd ℂ f K) (hc : HasCompactSupport p) (hp : ContDiff ℝ 1 p)
    (he : ∀ z ∈ K, p =ᶠ[𝓝 z] f) :
    Integrable (fun z ↦ F z * complexBar p z) volume := by
  have hh : Continuous (fun z ↦ F z * complexBar p z) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z ∈ K
    · apply (continuousAt_const (y := (0:ℂ))).congr
      filter_upwards [bar_eq_near (hf z hz) (he z hz)] with y hy
      exact (by simp [hy])
    · exact (hd z hz).mul (complexBar_continuous hp).continuousAt
  exact hh.integrable_of_hasCompactSupport
    ((complexBar_compact hc).mono (fun _ h ↦ right_ne_zero_of_mul h))

theorem contourIncrement.trans (hf : AnalyticOnNhd ℂ f U)
    (h₁ : contourIncrement U f x y a) (h₂ : contourIncrement U f y z b) :
    contourIncrement U f x z (a+b) := by
  obtain ⟨K,hK,hc,hx,_,F,ht,hd,he⟩ := h₁
  obtain ⟨L,hL,hc',_,hz,G,ht',hd',he'⟩ := h₂
  refine ⟨K ∪ L,union_subset hK hL,hc.union hc',Or.inl hx,Or.inr hz,
    fun u ↦ F u + G u,by simpa using ht.add ht',?_,?_⟩
  · intro u hu
    have h := (hd u (fun h ↦ hu (Or.inl h))).add (hd' u (fun h ↦ hu (Or.inr h)))
    rwa [sub_add_sub_cancel] at h
  · intro p hp hp' hp''
    have h₁' (u : ℂ) (hu : u ∈ K) := hp'' u (Or.inl hu)
    have h₂' (u : ℂ) (hu : u ∈ L) := hp'' u (Or.inr hu)
    have hi := contour_test_integrable (fun u hu ↦ (hd u hu).continuousAt) (hf.mono hK) hp hp' h₁'
    have hi' := contour_test_integrable (fun u hu ↦ (hd' u hu).continuousAt) (hf.mono hL) hp hp' h₂'
    simp_rw [add_mul]
    rw [integral_add hi hi',he p hp hp' h₁',he' p hp hp' h₂',mul_add]

theorem contourIncrement.unique (hu : IsOpen U) (hn : NoHoles U)
    (hf : AnalyticOnNhd ℂ f U) (h₁ : contourIncrement U f x y a)
    (h₂ : contourIncrement U f x y b) : a = b := by
  obtain ⟨K,hK,hc,_,_,F,ht,hd,he⟩ := h₁
  obtain ⟨L,hL,hc',_,_,G,ht',hd',he'⟩ := h₂
  have hd₀ : ∀ z ∉ K ∪ L, HasDerivAt (fun u ↦ F u - G u) 0 z := by
    intro z hz
    simpa using! (hd z (fun h ↦ hz (Or.inl h))).sub (hd' z (fun h ↦ hz (Or.inr h)))
  obtain ⟨hb,hs⟩ := contour_support (hc.union hc') (union_subset hK hL) hu hn hd₀
    (by simpa using ht.sub ht')
  obtain ⟨p,hp,hp',hp''⟩ := compact_extension hu hf ((hc.union hc').union hb.isCompact)
    (union_subset (union_subset hK hL) hs)
  have h : (∫ z, F z * complexBar p z) = ∫ z, G z * complexBar p z := by
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : F z = G z
    · exact congrArg (· * complexBar p z) hz
    have hmem : z ∈ tsupport (fun u ↦ F u - G u) :=
      subset_tsupport _ (sub_ne_zero.mpr hz)
    rw [(bar_eq_near (hf z (hs hmem)) (hp'' z (Or.inr hmem))).self_of_nhds,mul_zero,mul_zero]
  rw [he p hp hp' (fun _ h ↦ hp'' _ (Or.inl (Or.inl h))),
    he' p hp hp' (fun _ h ↦ hp'' _ (Or.inl (Or.inr h)))] at h
  exact mul_left_cancel₀ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
    (mul_pos zero_lt_two Real.pi_pos).ne')) h

end HeunSpectralTrees.Selection
