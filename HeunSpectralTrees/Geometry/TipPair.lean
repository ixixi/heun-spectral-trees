module

public import HeunSpectralTrees.Geometry.TipShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two holomorphic candidates for the terminal logarithm -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


open Planar
open scoped Real
variable {d : ℕ} {Γ : Fin d ≃ LocalRay k Q ξ} {α β : ℕ → ℝ} {v : ℂ} {a : ℝ}

structure TipPairAt (k : ℕ) (Q : Polynomial ℂ) (ξ : ℂ) (f g : ℂ → ℂ) (b : ℂ) : Prop where
  regular : Q.eval (ξ+b) ≠ 0
  analytic_first : AnalyticAt ℂ f b
  analytic_second : AnalyticAt ℂ g b
  transverse : (b * (deriv f b - deriv g b)).im < 0
  winners : ∀ δ, IsShortestRay k Q (ξ+b) δ →
    Complex.exp (f b) = terminalCoefficient δ ∨ Complex.exp (g b) = terminalCoefficient δ

structure TipPair (k : ℕ) (Q : Polynomial ℂ) (ξ : ℂ) (θ : ℝ)
    (γ δ : ℝ → ℂ) (f g : ℂ → ℂ) (F G : ℂ) : Prop where
  first : Complex.exp F = terminalCoefficient γ
  second : Complex.exp G = terminalCoefficient δ
  limit_first : Tendsto f (towardAngle θ) (𝓝 F)
  limit_second : Tendsto g (towardAngle θ) (𝓝 G)
  holds : ∀ᶠ b in towardAngle θ, TipPairAt k Q ξ f g b ∧ (f b - g b).im < (F-G).im

theorem next_antipode (H : RootInput k m Q P ξ) (ho : TipOrder k Q ξ d Γ α β)
    (i : Fin d) (ha : tipRadius α i = π) : nextFin i = i := by
  apply Γ.injective
  apply (initial_labels H.hk H.hd H.hQ H.hM ξ).1
  change initialDirection ξ (Γ (nextFin i)).val = initialDirection ξ (Γ i).val
  rw [(ho.nearest_left i).2.2.1,(ho.nearest_right i).2.2.1,ha,phase_pi,phase_neg_pi]

theorem RootInput.tip_pair (H : RootInput k m Q P ξ) (ho : TipOrder k Q ξ d Γ α β)
    (i : Fin d) : ∃ f g F G,
      TipPair k Q ξ (tipMiddle α i) (Γ (nextFin i)).val (Γ i).val f g F G := by
  obtain ⟨V,R,ρ,r,D,C,hx⟩ := root_expansion H.hk H.hm H.hm' H.hp
  let θ := fun j : Fin d => 2*π*turnLift d α j.val
  choose A s B hA using fun j => (Γ j).property.outer_stem H.hk H.hm H.hd H.hQ H.hM
    H.h H.hp (show initialDirection ξ (Γ j).val = phase (θ j) from (ho.initial j).symm)
    hx.outer_pos hx.inner_gt hx.domain
  let f := rootBranch k m P ξ (θ (nextFin i)) (tipRadius α i) (A (nextFin i)) D C
  let g := rootBranch k m P ξ (θ i) (-tipRadius α i) (A i) D C
  let l := towardAngle (tipMiddle α i)
  obtain ⟨hb,hv⟩ := towardAngle_iff.mp (tendsto_id : Tendsto id l l)
  have hv₁ : Tendsto unitDirection l (𝓝 (phase (θ (nextFin i) - tipRadius α i))) := by
    rw [phase_sub,show phase (θ (nextFin i)) = _ from ho.initial _,(ho.nearest_right i).2.2.1,
      mul_div_cancel_right₀ _ (phase_ne _)]
    exact hv
  have hv₂ : Tendsto unitDirection l (𝓝 (phase (θ i - (-tipRadius α i)))) := by
    rw [phase_sub,show phase (θ i) = _ from ho.initial _,(ho.nearest_left i).2.2.1,
      mul_div_cancel_right₀ _ (phase_ne _)]
    exact hv
  refine ⟨f,g,A (nextFin i) 0,A i 0,(hA _).value,(hA _).value,
    hx.branch_endpoint (hA _).holomorphic H.hk H.hm hb hv₁,
    hx.branch_endpoint (hA _).holomorphic H.hk H.hm hb hv₂,?_⟩
  have hw : ∀ᶠ b in l, ∀ δ, IsShortestRay k Q (ξ+b) δ →
      Complex.exp (f b) = terminalCoefficient δ ∨ Complex.exp (g b) = terminalCoefficient δ := by
    apply H.bisector_choice ho i
    intro L G hb' hv' hg γ hl
    rcases hl with hl|hl
    · exact (hx.realized (hA i) H.hk H.hm H.hd H.hQ H.hM H.h H.hp hb' hg H.hm'
        (Γ i).property (ho.initial i).symm hv' hl).mono fun _ h => Or.inr h
    · exact (hx.realized (hA (nextFin i)) H.hk H.hm H.hd H.hQ H.hM H.h H.hp hb' hg H.hm'
        (Γ _).property (ho.initial _).symm hv' hl).mono fun _ h => Or.inl h
  have ht : ∀ᶠ b in l, (f b-g b).im < (A (nextFin i) 0-A i 0).im ∧
      (b * (deriv f b-deriv g b)).im < 0 := by
    obtain ⟨ha,ha'⟩ := ho.departures.radius i
    by_cases h : collisionExponent k m * tipRadius α i < π
    · exact hx.power_transverse (hA _).holomorphic (hA _).holomorphic
        H.hk H.hm H.hm' H.hp ha h hb hv₁ hv₂
    have hα := root_exponent_le k H.hm'
    have he : tipRadius α i = π := by nlinarith
    have he' : collisionExponent k m = 1 := by nlinarith [Real.pi_pos]
    have hn := next_antipode H ho i he
    unfold f g
    rw [hn,he] at hv₁ ⊢
    exact hx.shift_transverse (hA i).holomorphic H.hk H.hp he' hb hv₁
  filter_upwards [collision_off_root H.h H.hp hb,hw,ht,
    hx.branch_analytic (hA (nextFin i)).holomorphic hb hv₁,
    hx.branch_analytic (hA i).holomorphic hb hv₂] with b hq hw' ht' h₁ h₂
  exact ⟨⟨hq,h₁.1,h₂.1,ht'.2,hw'⟩,ht'.1⟩

end HeunSpectralTrees.Geometry
