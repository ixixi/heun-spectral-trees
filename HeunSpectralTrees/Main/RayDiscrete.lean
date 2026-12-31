module

public import HeunSpectralTrees.Main.RayRecursion
import Mathlib.Tactic.Ring

/-! # Strict positivity for the discrete energy of any finite family -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open Geometry Polynomial Set Filter Topology Complex
open scoped ComplexConjugate Real

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ}
variable {ι : Type*} [Fintype ι] {Γ : ι → ℝ → ℂ} {a : ι → ℝ} {c : ι → ℂ}

theorem boundary_values (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 1 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hinj : Function.Injective Γ) (hc : ∑ i, c i = 0)
    (ht : weightedField Γ c t = 0) (hn : ∃ i, c i ≠ 0)
    (ha : OrderedAngles a) (hA : ∀ m, Starts (Γ m) t (a m)) :
    let F := weightedField Γ c
    (∀ j, initialTrace F (Γ j) = 2*(π:ℂ)*tipModel k a c j) ∧
    ∃ C : ℂ, ∀ j, terminalTrace F (Γ j) = C + 2*(π:ℂ)*endModel a c j := by
  intro F
  have hn' : ∃ x y : ι, x ≠ y := by
    obtain ⟨x,hx⟩ := hn
    by_contra! hh
    rw [Finset.sum_eq_single x (fun y _ hy => (hy (hh y x)).elim)
      (by simp)] at hc
    contradiction
  apply model_unique hk ha hn'
  intro i j hij
  let a' : ι → ℝ := fun m => if a m < a i then a m + 2*π else a m
  have hA' (m : ι) : Starts (Γ m) t (a' m) := by
    dsimp only [a']
    split
    · exact (hA m).turn
    · exact hA m
  choose b hb using fun m => (hγ m).radial_angles (by omega) hd hQ hm (hA' m)
  have h := endpoint_transport hγ hk hd hQ hm hq hinj hc ht hb hij.adj
  have he : forwardGap a i j = a' j - a' i := by
    dsimp only [a',forwardGap]
    rw [ite_eq_right (lt_irrefl _)]
    by_cases hle : a i ≤ a j
    · rw [ite_eq_left hle,ite_eq_right hle.not_gt]
    · rw [ite_eq_right hle,ite_eq_left (not_le.mp hle)]
      ring
  rw [he]
  exact h

theorem discrete_energy (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 1 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hinj : Function.Injective Γ) (hc : ∑ i, c i = 0)
    (ht : ∑ i, c i * Selection.rayMoment (Γ i) t = 0) (hn : ∃ i, c i ≠ 0)
    (ha : OrderedAngles a) (hA : ∀ m, Starts (Γ m) t (a m)) :
    0 < (∑ i, conj (c i) * (endModel a c i - tipModel k a c i)).re := by
  have h : weightedField Γ c t = 0 := by
    simp only [weightedField,rayField_eq,mul_neg,Finset.sum_neg_distrib,ht,neg_zero]
  obtain ⟨hp,C,hq'⟩ := boundary_values hγ hk hd hQ hm hq hinj hc h hn ha hA
  have hel := trace_energy hγ hk hd hQ hm hq hinj hc h hn
  dsimp only at hel
  have he (i : ι) : conj (c i) *
      (terminalTrace (weightedField Γ c) (Γ i) - initialTrace (weightedField Γ c) (Γ i)) =
      conj (c i) * C + 2*(π:ℂ)*(conj (c i) * (endModel a c i - tipModel k a c i)) := by
    rw [hp,hq']
    ring
  simp only [he,Finset.sum_add_distrib,← Finset.sum_mul,← map_sum,hc,map_zero,zero_mul,
    zero_add,← Finset.mul_sum] at hel
  rw [show (2:ℂ)*(π:ℂ) = ((2*π:ℝ):ℂ) by norm_cast,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at hel
  exact pos_of_mul_pos_right hel (by positivity)

end HeunSpectralTrees.Energy
