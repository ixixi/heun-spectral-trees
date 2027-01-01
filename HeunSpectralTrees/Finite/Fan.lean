module

public import HeunSpectralTrees.Finite.Physical

@[expose] public section

/-! # The lifted initial and terminal angles of consecutive rays -/

namespace HeunSpectralTrees.Finite

open Geometry Selection Real Set Filter Topology
open scoped Classical

noncomputable section

variable {k : ℕ} {X : Fin (k+1) → ℂ} {Γ : Fin (k+1) → ℝ → ℂ}

structure Fan (X : Fin (k+1) → ℂ) (Γ : Fin (k+1) → ℝ → ℂ) : Prop where
  order : 2 ≤ k
  mult : ∀ z, (rootPolynomial X).rootMultiplicity z < k
  mark : (rootPolynomial X).eval 0 ≠ 0
  ray : ∀ i, IsShortestRay k (rootPolynomial X) 0 (Γ i)
  starts : ∃ a : ℝ, ∀ i, Tendsto (fun s => unitDirection (Γ i s - 0)) (𝓝[>] 0)
    (𝓝 (phase (a+i.val*(2*π/((k:ℝ)+1)))))

def pairAt (Γ : Fin (k+1) → ℝ → ℂ) (i : Fin (k+1)) (b : Bool) :=
  if b then Γ (i+1) else Γ i

def widths (Γ : Fin (k+1) → ℝ → ℂ) (i : Fin (k+1)) := seamWidth (pairAt Γ i)

def step (k : ℕ) := 2*π/((k:ℝ)+1)

def detour (i : Fin (k+1)) : ℝ := if i = Fin.last k then 2*π else 0

theorem departure_step (a : ℝ) (i : Fin (k+1)) :
    (a+(i+1).val*step k)+detour i-(a+i.val*step k) = step k := by
  by_cases hi : i = Fin.last k
  · rw [detour,ite_eq_left hi,hi,Fin.last_add_one,Fin.val_zero,Fin.val_last,step]
    push_cast
    field_simp
    ring
  have hn : i.val + 1 < k+1 := by
    have hh : i.val ≠ k := fun e => hi (Fin.ext e)
    omega
  rw [detour,ite_eq_right hi,Fin.val_add_one_of_lt' hn,Nat.cast_add,Nat.cast_one]
  ring

theorem detour_phase (b : ℝ) (i : Fin (k+1)) : phase b = phase (b+detour i) := by
  by_cases hi : i = Fin.last k
  · rw [detour,ite_eq_left hi,phase_add,two_mul,phase_add,phase_pi]
    ring
  rw [detour,ite_eq_right hi,add_zero]

namespace Fan

variable (h : Fan X Γ)

include h in
theorem pos : 0 < k := by have := h.order; omega

include h in
theorem arc : step k ∈ Ioo (0:ℝ) (2*π) := by
  have hp : (0:ℝ) < k := by exact_mod_cast h.pos
  exact ⟨by unfold step; positivity,div_lt_self two_pi_pos (by linarith)⟩

include h in
theorem lifts :
    ∃ (a b : Fin (k+1) → ℝ), ∀ i,
      RadialAngles (Γ i) 0 (a i) (b i) ∧
      RadialAngles (Γ (i+1)) 0 (a i + step k) (b (i+1)+detour i) := by
  obtain ⟨a,ha⟩ := h.starts
  choose b hb using fun i => (h.ray i).radial_angles h.pos (natDegree_rootPolynomial X)
    (monic_rootPolynomial X) h.mult (ha i)
  refine ⟨fun i => a+i.val*step k,b,fun i => ⟨hb i,?_⟩⟩
  have he := (hb (i+1)).shift (detour_phase _ i)
  rw [add_sub_cancel_left] at he
  rw [show a+i.val*step k+step k = a+(i+1).val*step k+detour i by
    linarith [departure_step a i]]
  exact he

end Fan
end
end HeunSpectralTrees.Finite
