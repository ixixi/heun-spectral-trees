module

public import HeunSpectralTrees.Main.RayPair
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Three moving-tip periods -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open Geometry Polynomial Set Filter Topology Complex
open scoped ComplexConjugate Real
variable {k m n : ℕ} {Q : ℂ[X]} {t : ℂ} {γ δ ε : ℝ → ℂ} {a b d : ℝ}

theorem rays_ne (ha : Starts γ t a) (hb : Starts δ t b) (hab : b-a ∈ Ioo 0 (2*π)) :
    γ ≠ δ := by
  rintro rfl
  exact phase_gap_ne hab (tendsto_nhds_unique hb ha)

theorem triple_energy (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ)
    (hε : IsShortestRay k Q t ε) (hk : 1 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (ha : Starts γ t a) (hb : Starts δ t b) (hc : Starts ε t d)
    (hab : a < b) (hbd : b < d) (hda : d < a+2*π)
    (h₁ : coneExponent k * (b-a) = 2*m*(π/k))
    (h₂ : coneExponent k * (d-b) = 2*n*(π/k))
    (hl : m+n ≤ k)
    (u v w : ℂ) (hs : u+v+w = 0)
    (ht : u*Selection.rayMoment γ t + v*Selection.rayMoment δ t +
       w*Selection.rayMoment ε t = 0) (hn : v ≠ 0) :
    0 < chargeEnergy k m n u v w := by
  have hk' : 0 < k := by omega
  have had := hab.trans hbd
  have h₃ : coneExponent k * (d-a) = 2*(m+n:ℕ)*(π/k) := by
    rw [show d-a = (b-a)+(d-b) by ring,mul_add,h₁,h₂,Nat.cast_add]
    ring
  have hg := rays_ne ha hb ⟨by linarith,by linarith⟩
  have he := rays_ne ha hc ⟨by linarith,by linarith⟩
  have hf := rays_ne hb hc ⟨by linarith,by linarith⟩
  let Γ : Fin 3 → ℝ → ℂ := ![γ,δ,ε]
  let a' : Fin 3 → ℝ := ![a,b,d]
  let c : Fin 3 → ℂ := ![u,v,w]
  have hr (i : Fin 3) : IsShortestRay k Q t (Γ i) := by
    fin_cases i
    · exact hγ
    · exact hδ
    · exact hε
  have hi : Function.Injective Γ := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Γ,hg,hg.symm,he,he.symm,hf,hf.symm]
  have ho : OrderedAngles a' := by
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [a',hab.ne,hab.ne',had.ne,had.ne',hbd.ne,hbd.ne']
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [a'] <;> linarith [Real.pi_pos]
  have hstart (i : Fin 3) : Starts (Γ i) t (a' i) := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have hp := discrete_energy hr hk hd hQ hm hq hi
    (show ∑ i, c i = 0 by rw [Fin.sum_univ_three];exact hs)
    (by rw [Fin.sum_univ_three];exact ht) ⟨1,hn⟩ ho hstart
  have r₁ := kernel_return hk' (by omega : m ≤ k+1) h₁
  have r₂ := kernel_return hk' (by omega : n ≤ k+1) h₂
  have r₃ := kernel_return hk' (by omega : m+n ≤ k+1) h₃
  simp only [Fin.sum_univ_three,endModel,tipModel,forwardGap,
    show a' 0 = a from rfl,show a' 1 = b from rfl,show a' 2 = d from rfl,
    show c 0 = u from rfl,show c 1 = v from rfl,show c 2 = w from rfl,
    ite_eq_left le_rfl,ite_eq_left hab.le,ite_eq_left had.le,ite_eq_left hbd.le,
    ite_eq_right hab.not_ge,ite_eq_right hbd.not_ge,ite_eq_right had.not_ge,
    sub_self,mul_zero,kernel_zero,h₁,h₂,h₃,kernel_at,r₁,r₂,r₃] at hp
  unfold chargeEnergy
  convert hp using 2
  ring

end HeunSpectralTrees.Energy
