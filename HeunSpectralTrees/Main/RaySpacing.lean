module

public import HeunSpectralTrees.Main.RayTriple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The three gaps at a moving tip -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open Geometry Polynomial Set Filter Topology Complex
open scoped Real
variable {k m n : ℕ} {Q : ℂ[X]} {t : ℂ} {γ δ ε : ℝ → ℂ} {a b d : ℝ}

theorem three_gaps (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ)
    (hε : IsShortestRay k Q t ε) (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (ha : Starts γ t a) (hb : Starts δ t b) (hc : Starts ε t d)
    (hab : a < b) (hbd : b < d) (hda : d < a+2*π) :
    ∃ m n p : ℕ, 0 < m ∧ 0 < n ∧ 0 < p ∧ m+n+p = k+1 ∧
      coneExponent k * (b-a) = 2*m*(π/k) ∧
      coneExponent k * (d-b) = 2*n*(π/k) ∧
      coneExponent k * (a+2*π-d) = 2*p*(π/k) := by
  obtain ⟨m,hm₁,_,h₁⟩ := discrete_gap hγ hδ hk hd hQ hm hq ha hb ⟨by linarith,by linarith⟩
  obtain ⟨n,hn₁,_,h₂⟩ := discrete_gap hδ hε hk hd hQ hm hq hb hc ⟨by linarith,by linarith⟩
  obtain ⟨p,hp₁,_,h₃⟩ := discrete_gap hε hγ hk hd hQ hm hq hc ha.turn ⟨by linarith,by linarith⟩
  refine ⟨m,n,p,hm₁,hn₁,hp₁,?_,h₁,h₂,h₃⟩
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hh : (m+n+p:ℕ)*(2*(π/(k:ℝ))) = (k+1:ℕ)*(2*(π/(k:ℝ))) := by
    have he : (k:ℝ)*(π/(k:ℝ)) = π := mul_div_cancel₀ _ hk'.ne'
    push_cast
    linear_combination -h₁ - h₂ - h₃ + cone_period hk - 2*he
  exact_mod_cast mul_right_cancel₀ (by positivity : 2*(π/(k:ℝ)) ≠ 0) hh

theorem exists_long_gap (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ)
    (hε : IsShortestRay k Q t ε) (hk : 3 ≤ k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (ha : Starts γ t a) (hb : Starts δ t b) (hc : Starts ε t d)
    (hab : a < b) (hbd : b < d) (hda : d < a+2*π) :
    2*(π/k) < coneExponent k * (b-a) ∨ 2*(π/k) < coneExponent k * (d-b) ∨
      2*(π/k) < coneExponent k * (a+2*π-d) := by
  obtain ⟨m,n,p,hm₁,hn₁,hp₁,hs,h₁,h₂,h₃⟩ :=
    three_gaps hγ hδ hε (by omega) hd hQ hm hq ha hb hc hab hbd hda
  rw [h₁,h₂,h₃]
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h (j : ℕ) (hj : 1 < j) : 2*(π/k) < 2*j*(π/k) :=
    mul_lt_mul_of_pos_right (by linarith [show (1:ℝ) < j by exact_mod_cast hj]) (by positivity)
  exact (some_strict_gap hk hm₁ hn₁ hp₁ hs).imp (fun hm => h m hm.1)
    (Or.imp (fun hn => h n hn.1) (fun hp => h p hp.1))

end HeunSpectralTrees.Energy
