module

public import HeunSpectralTrees.Geometry.TipLabels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite common list of continued germs -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


open Planar
open scoped Real
variable {d : ℕ} {Γ : Fin d ≃ LocalRay k Q ξ} {α β : ℕ → ℝ} {v : ℂ} {a : ℝ}

open Selection
variable {f g : ℂ → ℂ} {b : ℂ}

variable {θ ε R x : ℝ} {F G₀ : ℂ}

structure LiftList (k m : ℕ) (Q P : Polynomial ℂ) (ξ : ℂ) (θ : ℝ)
    (D C : ℂ → ℂ) (F : TipLabel k Q ξ (phase θ) → ℂ → ℂ) : Prop where
  branch : ∀ i, ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧
    Complex.exp (A 0) = terminalCoefficient i.val.1 ∧
    F i = rootBranch k m P ξ (initialDirection ξ i.val.1).arg i.val.2 A D C
  winners : ∀ᶠ b in towardAngle θ, ∀ γ, IsShortestRay k Q (ξ+b) γ →
    ∃ i, Complex.exp (F i b) = terminalCoefficient γ

theorem label_argument (H : RootInput k m Q P ξ)
    (i : TipLabel k Q ξ (phase θ)) :
    initialDirection ξ i.val.1 = phase (initialDirection ξ i.val.1).arg ∧
    phase ((initialDirection ξ i.val.1).arg - i.val.2) = phase θ := by
  have h₁ := (initial_labels H.hk H.hd H.hQ H.hM ξ).2 ⟨i.val.1,i.property.1⟩
  have h₂ : initialDirection ξ i.val.1 = phase (initialDirection ξ i.val.1).arg := by
    rw [phase_arg (norm_ne_zero_iff.mp (h₁.trans_ne one_ne_zero)),unitDirection,h₁,
      Complex.ofReal_one,div_one]
  refine ⟨h₂,?_⟩
  rw [phase_sub,← h₂,i.property.2.2,mul_div_cancel_right₀ _ (phase_ne _)]

theorem RootInput.lift_list (H : RootInput k m Q P ξ) (θ : ℝ)
    {V R : AnnularPair → ℂ} {ρ r : ℝ} {D C : ℂ → ℂ}
    (hx : RootExpansion k m P ξ V R ρ r D C) :
    ∃ F, LiftList k m Q P ξ θ D C F := by
  choose A s B hA using fun i : TipLabel k Q ξ (phase θ) =>
    i.property.1.outer_stem H.hk H.hm H.hd H.hQ H.hM H.h H.hp
      (label_argument H i).1 hx.outer_pos hx.inner_gt hx.domain
  let F := fun i : TipLabel k Q ξ (phase θ) =>
    rootBranch k m P ξ (initialDirection ξ i.val.1).arg i.val.2 (A i) D C
  refine ⟨F,fun i => ⟨A i,(hA i).holomorphic,(hA i).value,rfl⟩,H.toward_winner ?_⟩
  intro L G hb hv hg δ γ a hn hl
  let i : TipLabel k Q ξ (phase θ) := ⟨(δ,a),hn.1,hn.2.1,hn.2.2.1⟩
  exact (hx.realized (hA i) H.hk H.hm H.hd H.hQ H.hM H.h H.hp hb hg H.hm' hn.1
    (label_argument H i).1 hv hl).mono fun _ h => ⟨i,h⟩

end HeunSpectralTrees.Geometry
