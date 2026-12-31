module

public import HeunSpectralTrees.Selection.BarrierSection
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# A fibre of equal action values lies in each adjacent component closure
-/

@[expose] public noncomputable section

open Filter Topology Metric Set

namespace HeunSpectralTrees.Selection

variable {ι : Type*}

def strictWinner (z : ι → ℂ) : Prop :=
  ∃ i, ∀ j, j ≠ i → (z j).re < (z i).re

theorem winner_combination {u v : ι → ℂ} (hu : strictWinner u)
    (hv : ∀ i j, (v i).re = (v j).re) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    strictWinner (a • u + b • v) := by
  obtain ⟨i,hi⟩ := hu
  refine ⟨i,?_⟩
  intro j hj
  simp only [Pi.add_apply,Pi.smul_apply,Complex.add_re,Complex.smul_re,smul_eq_mul,hv j i]
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hi j hj) ha) le_rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NormedSpace ℂ E] in
theorem approach_component {D : Set E} {p : E} {f : ℝ → E}
    (hc : ContinuousOn f (Icc 0 1)) (h₁ : f 1 ∈ connectedComponentIn D p)
    (h : MapsTo f (Ioc 0 1) D) : f 0 ∈ closure (connectedComponentIn D p) := by
  have hi := isPreconnected_Ioc.image f (hc.mono Ioc_subset_Icc_self)
  have hm : MapsTo f (Ioc 0 1) (connectedComponentIn D p) := by
    rw [connectedComponentIn_eq h₁]
    exact mapsTo_iff_image_subset.mpr (hi.subset_connectedComponentIn
      (mem_image_of_mem f (right_mem_Ioc.mpr zero_lt_one)) h.image_subset)
  have hx : (0:ℝ) ∈ closure (Ioc 0 1) := by
    rw [closure_Ioc zero_ne_one]
    exact left_mem_Icc.mpr zero_le_one
  exact (hc _ (left_mem_Icc.mpr zero_le_one)).mono Ioc_subset_Icc_self |>.mem_closure hx hm


variable [Fintype ι] [CompleteSpace E] {A : E → ι → ℂ} {G : E × (ι → ℂ) → E} {p x : E} {D : Set E}

theorem fibre_closure (ha : AnalyticAt ℂ A p)
    (hg : AnalyticAt ℂ G (p,A p)) (h₀ : G (p,A p) = p)
    (hl : ∀ᶠ x in 𝓝 p, G (x,A x) = x) (hr : ∀ᶠ q in 𝓝 (p,A p), A (G q) = q.2)
    (he : ∀ i j, (A p i).re = (A p j).re)
    (hd : ∀ᶠ y in 𝓝 p, y ∈ D ↔ strictWinner (A y))
    (hp : p ∈ closure (connectedComponentIn D x)) :
    ∀ᶠ y in 𝓝 p, A y = A p → y ∈ closure (connectedComponentIn D x) := by
  have ht := hg.continuousAt.tendsto
  rw [h₀] at ht
  obtain ⟨r,hr₀,hb⟩ := eventually_nhds_iff_ball.mp
    (hg.eventually_analyticAt.and (hr.and (ht.eventually hd)))
  let V := fun y ↦ (y,A y)
  have hv : ∀ᶠ y in 𝓝 p, V y ∈ ball (p,A p) r :=
    (continuousAt_id.prodMk_nhds ha.continuousAt).eventually (ball_mem_nhds _ hr₀)
  obtain ⟨z,⟨hz,hz',hz''⟩,hzD⟩ := mem_closure_iff_nhds.mp hp _ (hv.and (hl.and hd))
  have hw := hz''.mp (connectedComponentIn_subset _ _ hzD)
  filter_upwards [hv,hl] with y hy hy' hye
  let m := fun a : ℝ ↦ a • V z + (1-a) • V y
  have hm (a : ℝ) (h : a ∈ Icc (0:ℝ) 1) : m a ∈ ball (p,A p) r :=
    convex_ball _ _ hz hy h.1 (sub_nonneg.mpr h.2) (by abel)
  have hm₀ : G (m 0) = y := by simpa [m,V] using hy'
  have hm₁ : G (m 1) = z := by simpa [m,V] using hz'
  rw [← hm₀]
  apply approach_component (f := G ∘ m)
  · have hmc : Continuous m := by unfold m; fun_prop
    exact fun a h ↦ ((hb _ (hm a h)).1.continuousAt.comp (hmc.continuousAt)).continuousWithinAt
  · simpa only [Function.comp_apply,hm₁] using hzD
  · intro a h
    obtain ⟨_,h₁,h₂⟩ := hb _ (hm a (Ioc_subset_Icc_self h))
    apply h₂.mpr
    rw [h₁]
    change strictWinner (a • A z + (1-a) • A y)
    rw [hye]
    exact winner_combination hw he h.1 _

end HeunSpectralTrees.Selection
