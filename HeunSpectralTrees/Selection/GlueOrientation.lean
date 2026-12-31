module

public import HeunSpectralTrees.Selection.GlueConstants
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Orientation of a straight seam as an analytic germ
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t : ℂ} {s : ℝ} {i : Bool}
    {Γ : Bool → ℝ → ℂ} {F G : ℂ → ℂ} {γ : ℝ → ℂ} {U : Set ℂ}

def lineChart (γ : ℝ → ℂ) (s : ℝ) (F : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ F (γ s) ∧ deriv F (γ s) ≠ 0 ∧ ∀ᶠ u in 𝓝 s, F (γ u) = u

def sideHalf (i : Bool) : Set ℂ := if i then {w | w.im < 0} else {w | 0 < w.im}

theorem sideHalf_open (i : Bool) : IsOpen (sideHalf i) := by
  cases i
  · exact isOpen_lt continuous_const Complex.continuous_im
  · exact isOpen_lt Complex.continuous_im continuous_const

theorem sideHalf_convex (i : Bool) : Convex ℝ (sideHalf i) := by
  cases i
  · exact convex_halfSpace_im_gt _
  · exact convex_halfSpace_im_lt _

theorem lineChart.near (h : lineChart γ s F) (hc : Continuous γ) :
    ∀ᶠ u in 𝓝 s, lineChart γ u F :=
  (hc.continuousAt.eventually h.1.eventually_analyticAt).and
    ((hc.continuousAt.eventually (h.1.deriv.continuousAt.eventually_ne h.2.1)).and
      (eventually_eventually_nhds.mpr h.2.2))

theorem lineChart.unique (h : lineChart γ s F) (hg : lineChart γ s G) (hc : Continuous γ) :
    F =ᶠ[𝓝 (γ s)] G := by
  apply (h.1.frequently_eq_iff_eventually_eq hg.1).mp
  intro hn
  obtain ⟨r,⟨hr,hr',hr''⟩,hr₀⟩ := ((((hc.tendsto s).eventually
    (eventually_nhdsWithin_iff.mp hn)).and (h.2.2.and hg.2.2)).filter_mono
    (show 𝓝[>] s ≤ 𝓝 s from nhdsWithin_le_nhds) |>.and (show ∀ᶠ r in 𝓝[>] s, s < r from self_mem_nhdsWithin)).exists
  exact hr (fun he ↦ hr₀.ne (Complex.ofReal_injective
    (h.2.2.self_of_nhds.symm.trans ((congrArg F he.symm).trans hr'))))
    (hr'.trans hr''.symm)

theorem AdjacentPair.straight (h : AdjacentPair ξ t Γ) (hs : 0 < s)
    (hf : lineChart (Γ i) s F) :
    ∀ᶠ z in 𝓝 (Γ i s), (F z).im ≠ 0 ↔ z ∈ rayComplement Γ := by
  have hd := natDegree_rootPolynomial ξ
  have hQ := monic_rootPolynomial ξ
  have hi := h.ray i
  let C := fun z ↦ distanceTo k (rootPolynomial ξ) t t {z}
  have hC : Continuous C := (continuous_distanceTo h.pos hd h.mult t).comp
    (continuous_const.prodMk continuous_id)
  have ht := hC.tendsto (Γ i s)
  rw [show C (Γ i s) = s from hi.time hs.le] at ht
  have hr := Complex.continuous_re.continuousAt.tendsto.comp hf.1.continuousAt.tendsto
  rw [hf.2.2.self_of_nhds,Complex.ofReal_re] at hr
  have he := hf.1.hasStrictDerivAt.eventually_left_inverse hf.2.1
  filter_upwards [avoid_other_rays (i := i) h.ray h.injective h.pos hd hQ h.mult hs,
    ht.eventually hf.2.2,hr.eventually hf.2.2,continuousAt_id.eventually_ne
      (hi.regular h.pos hd h.mult hs).1,he,((hi.2.1.tendsto s).comp hr).eventually he]
    with z hoth h₁ h₂ hne h₃ h₄
  constructor
  · intro hz j
    by_cases hj : j = i
    · subst j
      rintro ⟨r,rfl⟩
      rcases le_or_gt r 0 with hr'|hr'
      · exact hne (hi.1 _ hr')
      rw [show C (Γ i r) = r from hi.time hr'.le] at h₁
      exact hz (by rw [h₁,Complex.ofReal_im])
    exact hoth j hj
  · intro hz hzero
    have he' : F (Γ i (F z).re) = F z := h₂.trans (Complex.ext rfl hzero.symm)
    dsimp only [Function.comp_apply] at h₄
    rw [he',h₃] at h₄
    exact hz i ⟨_,h₄.symm⟩

end HeunSpectralTrees.Selection
