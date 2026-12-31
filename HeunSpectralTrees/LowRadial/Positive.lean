module
public import HeunSpectralTrees.LowRadial.Pole
public import HeunSpectralTrees.LowRadial.Growth
import Mathlib.Tactic.Linarith

/-! # Bounded harmonic functions with finitely many exceptional boundary points -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology InnerProductSpace

variable {a b : ℝ} {f : ℂ → ℝ}

theorem strip_nonneg (E : Finset ℂ)
    (hf : HarmonicOnNhd f (strip a b)) (hm : ∃ M : ℝ, ∀ z ∈ strip a b, M ≤ f z)
    (hb : ∀ p, edge a b p → p ∉ E → above a b f p) :
    ∀ z ∈ strip a b, 0 ≤ f z := by
  classical
  induction E using Finset.induction_on generalizing f with
  | empty => exact no_exceptions hf (fun p hp => hb p hp (by simp)) hm
  | @insert p E _ ih =>
    by_cases hp : edge a b p
    · obtain ⟨M,hM⟩ := hm
      intro z hz
      apply erase_perturbation (y := pole a b p z)
      intro ε hε
      have hh := pole_harmonic hp
      have hn := pole_nonneg hp
      refine ih (f := fun y => f y+ε*pole a b p y)
        (fun y hy => HarmonicAt.add (hf y hy) (HarmonicAt.const_smul (c := ε) (hh y hy)))
        ⟨M,fun y hy => (hM y hy).trans (le_add_of_nonneg_right
          (mul_nonneg hε.le (hn y hy)))⟩ ?_ z hz
      intro q hq hq'
      by_cases he : q = p
      · subst q
        refine ⟨1,one_pos,?_⟩
        filter_upwards [self_mem_nhdsWithin,pole_large hp ((1-M)/ε)] with y hy hy'
        linarith only [hM y hy,(div_le_iff₀ hε).mp hy']
      · exact add_above (hb q hq (by simp [he,hq'])) hn hε
    · apply ih hf hm
      intro q hq hq'
      have he : q ≠ p := fun e => hp (e ▸ hq)
      exact hb q hq (by simp [he,hq'])

theorem base_neBot (h : a < b) (x : ℝ) : (𝓝[strip a b] (⟨x,a⟩ : ℂ)).NeBot := by
  have ht : Tendsto (fun y : ℝ => (⟨x,y⟩ : ℂ)) (𝓝[>] a) (𝓝[strip a b] (⟨x,a⟩ : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun y : ℝ => (⟨x,y⟩ : ℂ)) := by
        rw [show (fun y : ℝ => (⟨x,y⟩ : ℂ)) = (fun y : ℝ => (x:ℂ)+(y:ℂ)*I) by
          funext y; exact (re_add_im (⟨x,y⟩ : ℂ)).symm]
        fun_prop
      exact hc.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)]
        with y hy hy' using ⟨hy,hy'⟩
  exact ht.neBot

theorem strip_positive (E : Finset ℂ)
    (hf : HarmonicOnNhd f (strip a b)) (hm : ∃ M : ℝ, ∀ z ∈ strip a b, M ≤ f z)
    (hb : ∀ p, edge a b p → p ∉ E → above a b f p) :
    ∀ z ∈ strip a b, 0 < f z := by
  classical
  have hn := strip_nonneg E hf hm hb
  intro z hz
  by_contra! h
  have h₀ : IsLocalMin f z := by
    filter_upwards [(strip_open _ _).mem_nhds hz] with y hy using h.trans (hn y hy)
  obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset (E.image Complex.re)
  let p : ℂ := ⟨x,a⟩
  have hp : p ∉ E := fun e => hx (Finset.mem_image.mpr ⟨p,e,rfl⟩)
  obtain ⟨c,hc,hc'⟩ := hb p (Or.inl rfl) hp
  have : (𝓝[strip a b] p).NeBot := base_neBot (hz.1.trans hz.2) x
  obtain ⟨y,hy,hy'⟩ := (hc'.and (show ∀ᶠ y in 𝓝[strip a b] p, y ∈ strip a b from
    self_mem_nhdsWithin)).exists
  exact hc.not_ge (hy.trans ((min_constant hf hz h₀ y hy').le.trans h))

end HeunSpectralTrees.LowRadial
