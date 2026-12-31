module

public import HeunSpectralTrees.Selection.SectorCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Angular gaps counted by root labels
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial
open scoped Classical Real
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t : ℂ} {ι : Type*} [Finite ι]
    {Γ : ι → ℝ → ℂ}

def crossedRoots (ξ : Fin (k+1) → ℂ) (γ δ : ℝ → ℂ) :=
  Finset.univ.filter fun l ↦ turnValue γ (ξ l) < turnValue δ (ξ l)

theorem crossedRoots_self (ξ : Fin (k+1) → ℂ) (γ : ℝ → ℂ) :
    (crossedRoots ξ γ γ).card = 0 := by simp [crossedRoots]

theorem gap_labels (hγ : ∀ i, IsShortestRay k (rootPolynomial ξ) t (Γ i))
    (hinj : Function.Injective Γ) (hk : 0 < k)
    (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k)
    (ht : (rootPolynomial ξ).eval t ≠ 0) :
    ∃ D : ι → ℂ, Function.Injective D ∧ ∀ i j, (crossedRoots ξ (Γ i) (Γ j)).card < k+1 ∧
      phase (2*π*((crossedRoots ξ (Γ i) (Γ j)).card:ℝ)/(k+1)) * D j = D i := by
  have hd := natDegree_rootPolynomial ξ
  have hQ := monic_rootPolynomial ξ
  obtain ⟨d,hdi,hd'⟩ := ray_labels hk hd hQ hm ht
  let D := fun i ↦ d ⟨_,hγ i⟩
  have hlim (i : ι) {a b : ℝ} (h : RadialAngles (Γ i) t a b) : phase a = D i := by
    obtain ⟨A,_,he,h₀,_⟩ := h
    have h' : Tendsto (fun s ↦ unitDirection (Γ i s-t)) (𝓝[>] 0) (𝓝 (phase a)) := by
      apply ((show Continuous phase by unfold phase; fun_prop).continuousAt.tendsto.comp h₀).congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (he s hs).symm
    exact tendsto_nhds_unique h' (hd' ⟨_,hγ i⟩).2.1
  refine ⟨D,fun i j h ↦ hinj (congrArg Subtype.val (hdi h)),?_⟩
  intro i j
  by_cases he : i = j
  · simp [he,crossedRoots_self,phase]
  obtain ⟨a,b,c,d',hA,hC,h⟩ := sector_pair (hγ i) (hγ j) (hinj.ne he) hk hd hQ hm ht
  have heq : ((crossedRoots ξ (Γ i) (Γ j)).card:ℝ) =
      (k+1:ℝ)*(a-c)/(2*π) := sector_pair_count hγ hinj hk hm ht hA hC h
  have hn : 0 < (k+1:ℝ) := by positivity
  refine ⟨?_,?_⟩
  · have hh := mul_lt_mul_of_pos_left h.2 hn
    have hv := heq.trans_lt ((div_lt_iff₀ Real.two_pi_pos).mpr hh)
    exact_mod_cast hv
  · rw [heq,show 2*π*((k+1:ℝ)*(a-c)/(2*π))/(k+1) = a-c by
      have := Real.pi_pos
      field_simp,← hlim j hC,← hlim i hA,← phase_add,sub_add_cancel]

theorem unit_gap (hγ : ∀ i, IsShortestRay k (rootPolynomial ξ) t (Γ i))
    (hinj : Function.Injective Γ) (hk : 0 < k)
    (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k)
    (ht : (rootPolynomial ξ).eval t ≠ 0) (hfull : Nat.card ι = k+1) (j : ι) :
    ∃ i, (crossedRoots ξ (Γ i) (Γ j)).card = 1 := by
  obtain ⟨D,hi,hh⟩ := gap_labels hγ hinj hk hm ht
  let F : ι → Fin (k+1) := fun i ↦ ⟨_,(hh i j).1⟩
  have hF : Function.Injective F := by
    intro i l he
    have he' : (crossedRoots ξ (Γ i) (Γ j)).card =
        (crossedRoots ξ (Γ l) (Γ j)).card := congrArg Fin.val he
    apply hi
    rw [← (hh i j).2,← (hh l j).2,he']
  have hsurj : Function.Surjective F :=
    ((Nat.bijective_iff_injective_and_card F).mpr ⟨hF,by simp [hfull]⟩).2
  obtain ⟨i,h⟩ := hsurj ⟨1,by omega⟩
  exact ⟨i,congrArg Fin.val h⟩

end HeunSpectralTrees.Selection
