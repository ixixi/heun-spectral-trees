module

public import HeunSpectralTrees.Main.TreeBranch
public import HeunSpectralTrees.Main.TreeCochain
import Mathlib.Tactic.Linarith

/-! # Compatible lifts on all closed arcs of a finite embedded tree -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Set Filter Complex SimpleGraph

theorem path_argument {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hn : ∀ u ∈ Icc (0:ℝ) 1, f u ≠ 0) :
    ∃ a : ℝ → ℝ, ContinuousOn a (Icc 0 1) ∧
      ∀ u ∈ Icc (0:ℝ) 1, phase (a u) = unitDirection (f u) := by
  let g := fun u : ℝ ↦ max 0 (min 1 u)
  have hg (u : ℝ) : g u ∈ Icc 0 1 := ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  obtain ⟨a,ha,he⟩ := phase_lift (convex_univ (𝕜 := ℝ)) isOpen_univ univ_nonempty
    (hf.comp (show ContinuousOn g univ by unfold g; fun_prop) (fun u _ ↦ hg u))
    (fun u _ ↦ hn _ (hg u))
  refine ⟨a,ha.mono (subset_univ _),fun u hu ↦ ?_⟩
  simpa only [Function.comp_apply,g,min_eq_right hu.2,max_eq_right hu.1]
    using (he u (mem_univ _)).symm

variable {V E : Type*} [Fintype V] [Fintype E] {src dst : E → V} {p : V → ℂ}
  {γ : E → ℝ → ℂ} {x : ℂ}

theorem compatible_arguments (ht : (incidenceGraph src dst).IsTree)
    (hn : ∀ e, src e ≠ dst e) (hi : Function.Injective fun e ↦ s(src e,dst e))
    (hc : ∀ e, ContinuousOn (γ e) (Icc 0 1))
    (h₀ : ∀ e, γ e 0 = p (src e)) (h₁ : ∀ e, γ e 1 = p (dst e))
    (hv : ∀ v, p v ≠ x) (hg : ∀ e, ∀ u ∈ Icc (0:ℝ) 1, γ e u ≠ x) :
    ∃ (θ : V → ℝ) (φ : E → ℝ → ℝ), (∀ v, phase (θ v) = unitDirection (p v-x)) ∧
      (∀ e, φ e 0 = θ (src e)) ∧ (∀ e, φ e 1 = θ (dst e)) ∧
      (∀ e, ContinuousOn (φ e) (Icc 0 1)) ∧
      ∀ e, ∀ u ∈ Icc (0:ℝ) 1, phase (φ e u) = unitDirection (γ e u - x) := by
  obtain ⟨v⟩ := ht.connected.nonempty
  choose a ha he using fun e ↦ path_argument ((hc e).sub continuousOn_const)
    (fun u hu ↦ sub_ne_zero.mpr (hg e u hu))
  obtain ⟨θ,hθ,hinc⟩ := prescribe_increments ht hn hi v (p v - x).arg
    (fun e ↦ a e 1 - a e 0)
  let g := fun w ↦ unitDirection (p w - x) / phase (θ w)
  have h (e : E) : g (src e) = g (dst e) := by
    have h0 := he e 0 ⟨le_rfl,zero_le_one⟩
    have h1 := he e 1 ⟨zero_le_one,le_rfl⟩
    simp only [Pi.sub_apply,h₀] at h0
    simp only [Pi.sub_apply,h₁] at h1
    rw [show g (src e) = phase (a e 0 - θ (src e)) by rw [phase_sub,h0],
        show g (dst e) = phase (a e 1 - θ (dst e)) by rw [phase_sub,h1]]
    congr 1
    linarith [hinc e]
  have hg' (w : V) : g w = 1 := by
    rw [equal_on_graph ht.connected h w v]
    dsimp only [g]
    rw [hθ,phase_arg (sub_ne_zero.mpr (hv v)),← phase_arg (sub_ne_zero.mpr (hv v)),
      phase,div_self (exp_ne_zero _)]
  let φ := fun e (u : ℝ) ↦ a e u - (a e 0 - θ (src e))
  refine ⟨θ,φ,fun w ↦ ((div_eq_one_iff_eq (exp_ne_zero _)).mp (hg' w)).symm,
    fun e ↦ sub_sub_cancel _ _,?_,fun e ↦ (ha e).sub continuousOn_const,?_⟩
  · intro e
    dsimp only [φ]
    linarith [hinc e]
  intro e u hu
  have h0 := he e 0 ⟨le_rfl,zero_le_one⟩
  simp only [Pi.sub_apply,h₀] at h0
  dsimp only [φ]
  rw [phase_sub,phase_sub,h0,show unitDirection (p (src e)-x) / phase (θ (src e)) = 1
    from hg' (src e),div_one,he e u hu,Pi.sub_apply]

end HeunSpectralTrees.Planar
