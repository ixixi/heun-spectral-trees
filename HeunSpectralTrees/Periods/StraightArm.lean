module

public import HeunSpectralTrees.Main.CornerChart
public import HeunSpectralTrees.Main.FluxPair
public import HeunSpectralTrees.Periods.Separated
import Mathlib.Tactic.Linarith

/-! # A straight open segment of the tree has exactly two minimizing rays -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Geometry Planar Transfer Polynomial MeasureTheory Filter Set Metric
open scoped Topology

variable {k d : ℕ} {Q : ℂ[X]} {t : ℂ} {z : Fin d → ℝ → ℂ} {θ : ℕ → ℝ} {r : ℝ}

theorem line_arm_side (h : ArmChart k Q t d r z θ) {f : ℂ → ℝ} {g : ℝ → ℂ}
    (hf : Continuous f) (ht : t ∈ spectralTree k Q)
    (hg : ∀ᶠ w in 𝓝 t, w ∈ spectralTree k Q → w = g (f w)) (i : Fin d) :
    ∃ b : ℝ, b ≠ f t ∧ ∀ a ∈ Set.uIcc (f t) b, a ≠ f t → g a ∈ z i '' Ioo 0 r := by
  have hh := (h.continuous i) 0 (show (0:ℝ) ∈ Ico 0 r from ⟨le_rfl,h.radius_pos⟩)
  change Tendsto (z i) (𝓝[Ico 0 r] 0) (𝓝 (z i 0)) at hh
  rw [h.start] at hh
  obtain ⟨ε,hε,h₁⟩ := Metric.mem_nhdsWithin_iff.mp (hh.eventually hg)
  let u := min r ε/2
  have hu : 0 < u := half_pos (lt_min h.radius_pos hε)
  have hr : u < r := (half_lt_self (lt_min h.radius_pos hε)).trans_le (min_le_left _ _)
  have he : u < ε := (half_lt_self (lt_min h.radius_pos hε)).trans_le (min_le_right _ _)
  have hs : Icc (0:ℝ) u ⊆ Ico 0 r := fun _ hv => ⟨hv.1,hv.2.trans_lt hr⟩
  have h₂ (v) (hv : v ∈ Icc (0:ℝ) u) : z i v = g (f (z i v)) := by
    apply h₁ ⟨by simpa [mem_ball,Real.dist_eq,abs_of_nonneg hv.1] using hv.2.trans_lt he,hs hv⟩
    rcases hv.1.eq_or_lt with h'|h'
    · rwa [← h',h.start]
    obtain ⟨γ,δ,hp,_⟩ := h.pairs i
    exact (hp _ ⟨h',hv.2.trans_lt hr⟩).mem
  refine ⟨f (z i u),?_,?_⟩
  · intro e
    have heq : z i u = z i 0 := by
      rw [h₂ u (right_mem_Icc.mpr hu.le),e,h.start]
      exact (hg.self_of_nhds ht).symm
    exact hu.ne' (h.injective i ⟨hu.le,hr⟩ ⟨le_rfl,h.radius_pos⟩ heq)
  intro a ha hn
  have hc : ContinuousOn (fun v => f (z i v)) (Icc 0 u) := hf.comp_continuousOn
    ((h.continuous i).mono hs)
  obtain ⟨v,hv,hv'⟩ := intermediate_value_uIcc (a := 0) (b := u) (f := fun v => f (z i v))
    (by rwa [uIcc_of_le hu.le])
    (show a ∈ uIcc (f (z i 0)) (f (z i u)) by rwa [h.start])
  rw [uIcc_of_le hu.le] at hv
  refine ⟨v,⟨lt_of_le_of_ne hv.1 ?_,hv.2.trans_lt hr⟩,(h₂ v hv).trans (congrArg g hv')⟩
  rintro rfl
  exact hn (hv'.symm.trans (congrArg f (h.start i)))

theorem line_arm_bound (h : ArmChart k Q t d r z θ) {f : ℂ → ℝ} {g : ℝ → ℂ}
    (hf : Continuous f) (ht : t ∈ spectralTree k Q)
    (hg : ∀ᶠ w in 𝓝 t, w ∈ spectralTree k Q → w = g (f w)) : d ≤ 2 := by
  choose b hb hi using line_arm_side h hf ht hg
  let side (i : Fin d) := decide (b i < f t)
  have hs : Function.Injective side := by
    intro i j he
    by_contra hn
    have hh : b i < f t ↔ b j < f t := by simpa [side] using he
    have hsep (a : ℝ) (h₁ : a ∈ uIcc (f t) (b i)) (h₂ : a ∈ uIcc (f t) (b j))
        (ha : a ≠ f t) : False :=
      disjoint_left.mp (h.disjoint hn) (hi i a h₁ ha) (hi j a h₂ ha)
    rcases lt_or_gt_of_ne (hb i) with h₀|h₀
    · have h₁ := hh.mp h₀
      let a := max (b i) (b j)
      have h₂ : a < f t := max_lt h₀ h₁
      exact hsep a (by rw [uIcc_of_ge h₀.le]; exact ⟨le_max_left _ _,h₂.le⟩)
        (by rw [uIcc_of_ge h₁.le]; exact ⟨le_max_right _ _,h₂.le⟩) h₂.ne
    have h₁ := lt_of_le_of_ne (le_of_not_gt (mt hh.mpr h₀.not_gt)) (Ne.symm (hb j))
    let a := min (b i) (b j)
    have h₂ : f t < a := lt_min h₀ h₁
    exact hsep a (by rw [uIcc_of_le h₀.le]; exact ⟨h₂.le,min_le_left _ _⟩)
      (by rw [uIcc_of_le h₁.le]; exact ⟨h₂.le,min_le_right _ _⟩) h₂.ne'
  simpa using Fintype.card_le_of_injective side hs

theorem ordinary_of_straight (hk : 3 ≤ k) (hF : FullOrientation k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k)
    (ht : Q.eval t ≠ 0) (htie : IsTie k Q t)
    {f : ℂ → ℝ} {g : ℝ → ℂ} (hf : Continuous f)
    (hg : ∀ᶠ w in 𝓝 t, w ∈ spectralTree k Q → w = g (f w)) :
    ordinaryPoint k Q t := by
  obtain ⟨n,r,z,θ,h,he⟩ := nonroot_chart hk hF hd hQ hm ht htie
  have hn := line_arm_bound h hf (Or.inr ⟨ht,htie⟩) hg
  have hk' : 0 < k := by omega
  have : Finite (LocalRay k Q t) := (shortestRay_count hk' hd hQ hm ht).2.1
  refine ⟨ht,htie,?_⟩
  intro γ δ η hγ hδ hη hne
  by_contra! hnot
  let X : Fin 3 → LocalRay k Q t := ![⟨γ,hγ⟩,⟨δ,hδ⟩,⟨η,hη⟩]
  have hx : Function.Injective X := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [X,hne,hne.symm,hnot.1,hnot.1.symm,hnot.2,hnot.2.symm]
  have hl := Nat.card_le_card_of_injective X hx
  rw [Nat.card_fin] at hl
  omega

end HeunSpectralTrees.Periods
