module

public import HeunSpectralTrees.Main.CornerPair
public import HeunSpectralTrees.Periods.EdgeSelection
import Mathlib.Tactic.Linarith

/-! # Uniqueness of the orientation on a two-ray arc -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Periods Complex Filter Set Transfer Selection Polynomial
open scoped Topology Real

variable {k : ℕ} {Q : ℂ[X]} {t v : ℂ} {γ δ : ℝ → ℂ}

theorem OrientedPair.ne (h : OrientedPair k Q t v γ δ) : γ ≠ δ := by
  rintro rfl
  have := h.negative
  simp at this

theorem OrientedPair.mem (h : OrientedPair k Q t v γ δ) : t ∈ spectralTree k Q :=
  Or.inr ⟨h.regular,γ,δ,h.left,h.right,h.ne⟩

theorem OrientedPair.unique (h : OrientedPair k Q t v γ δ)
    {α β : ℝ → ℂ} (hα : IsShortestRay k Q t α) (hβ : IsShortestRay k Q t β)
    (hs : ((rayMoment α t - rayMoment β t)/(k:ℂ)*v).im < 0) : α = γ ∧ β = δ := by
  rcases h.exhaust _ hα with rfl|rfl <;> rcases h.exhaust _ hβ with rfl|rfl
  · simp at hs
  · exact ⟨rfl,rfl⟩
  · rw [← neg_sub,neg_div,neg_mul,neg_im] at hs
    linarith [h.negative]
  · simp at hs

def leftIndex (h : OrientedPair k Q t v γ δ) : LocalRay k Q t := ⟨γ,h.left⟩
def rightIndex (h : OrientedPair k Q t v γ δ) : LocalRay k Q t := ⟨δ,h.right⟩

theorem OrientedPair.cases (h : OrientedPair k Q t v γ δ)
    (i : LocalRay k Q t) : i = leftIndex h ∨ i = rightIndex h :=
  (h.exhaust _ i.property).imp Subtype.ext Subtype.ext

theorem OrientedPair.index_ne (h : OrientedPair k Q t v γ δ) :
    leftIndex h ≠ rightIndex h := fun e ↦ h.ne (congrArg Subtype.val e)

variable {F : LocalRay k Q t → ℂ → ℂ}

theorem OrientedPair.winners (h : OrientedPair k Q t v γ δ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hF : SideField k Q t F) :
    ∀ᶠ w in 𝓝 t, IsTie k Q w ↔
      (F (leftIndex h) w).re = metricHeight k Q w ∧
        (F (rightIndex h) w).re = metricHeight k Q w := by
  filter_upwards [hF.tie hk hd hQ hm] with w hw
  rw [hw]
  refine ⟨?_,fun e ↦ ⟨_,_,h.index_ne,e⟩⟩
  rintro ⟨i,j,hi,h₁,h₂⟩
  rcases h.cases i with rfl|rfl <;> rcases h.cases j with rfl|rfl
  · exact (hi rfl).elim
  · exact ⟨h₁,h₂⟩
  · exact ⟨h₂,h₁⟩
  · exact (hi rfl).elim

theorem OrientedPair.branches (h : OrientedPair k Q t v γ δ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hF : SideField k Q t F) :
    TwoBranches k Q t γ δ (-(F (leftIndex h))) (-(F (rightIndex h))) := by
  let i := leftIndex h
  let j := rightIndex h
  have hm' : ∀ᶠ w in 𝓝 t, metricHeight k Q w = max (F i w).re (F j w).re := by
    filter_upwards [hF.height] with w hw
    apply le_antisymm _ (max_le (hw.2 (mem_range_self _)) (hw.2 (mem_range_self _)))
    obtain ⟨l,hl⟩ := hw.1
    rw [← hl]
    rcases h.cases l with rfl|rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine ⟨(hF.analytic i).neg,(hF.analytic j).neg,?_,?_,
    (hF.variation i).neg,(hF.variation j).neg,?_,?_,?_,?_⟩
  · rw [Pi.neg_apply,neg_neg]; exact hF.terminal i
  · rw [Pi.neg_apply,neg_neg]; exact hF.terminal j
  · simp only [Pi.neg_apply,neg_re,hF.value]
  · intro he
    have hh := h.negative
    rw [(hF.variation i).neg.deriv,(hF.variation j).neg.deriv,neg_inj] at he
    have hr : rayMoment γ t = rayMoment δ t :=
      mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr hk.ne')) he
    simp [hr] at hh
  · simpa only [Pi.neg_apply,neg_re,neg_neg] using hm'
  filter_upwards [hm',h.winners hk hd hQ hm hF] with w hw he
  simp only [he,Pi.neg_apply,neg_re,neg_inj,hw]
  constructor
  · exact fun h ↦ h.1.trans h.2.symm
  intro h'
  simp [i,j,h']

end HeunSpectralTrees.Planar
