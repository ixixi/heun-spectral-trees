module

public import HeunSpectralTrees.Main.RayBridge
public import HeunSpectralTrees.Main.RayAdjacent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Limiting transport of the weighted traces between two consecutive angles -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Geometry Polynomial Set Filter Topology Complex
open scoped Real

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {ξ : Fin (k+1) → ℂ} {l : Filter ℝ}
variable {ι : Type*} [Fintype ι] {Γ : ι → ℝ → ℂ} {i j : ι} {a : ι → ℝ}
variable {θ : ι → ℝ → ℝ} {V : ℝ → ℝ → ℂ} {α : ℝ} {B : ℂ} {c : ι → ℂ}

def arcTrace (F : ℂ → ℂ) (t : ℂ) (γ : ℝ → ℂ) (θ : ℝ → ℝ) (V : ℝ → ℝ → ℂ)
    (σ r : ℝ) :=
  frameFactor V θ γ t r * bankTrace F γ σ (crossingTime γ t r)

theorem arc_limit (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hξ : Q.roots = ↑(List.ofFn ξ))
    (hV : EndFrame l k Q t (rationalPart ξ t (weightedField Γ c)) α V B)
    (hp : ∀ m, Passage l (Γ m) t (a m) (θ m))
    (ha : Adjacent a i j) :
    let F := weightedField Γ c
    Tendsto (fun r => arcTrace F t (Γ j) (θ j) V (-1) r -
      arcTrace F t (Γ i) (θ i) V 1 r) l (𝓝 0) := by
  intro F
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C := ε / (2*π)
  have hC : 0 < C := by unfold C; positivity
  have hx := ha.stable fun m => (hp m).angle
  have hr := eventually_all.mpr (fun m => (hp m).cross)
  filter_upwards [hV.regular,hx,hr,hV.decay C hC] with r hv ha' h h'
  have hgap : θ j r - θ i r ∈ Ioo 0 (2*π) := ha'.rise
  rw [dist_zero_right]
  have h₁ := (h i).1
  have h₂ := (h j).1
  have hz := cross_bound hγ hk hd hQ hm hq hξ c i j h₁.2.1 h₂.2.1 hv.1
    (h i).2 (h j).2 h₁.2.2.2.1 h₂.2.2.2.1 (sub_pos.mp hgap.1)
    (ha'.arc hγ h) (fun x => (hv.2.2 x).1) hv.2.1 (fun x => (hv.2.2 x).2) h'
  exact hz.trans_lt ((mul_lt_mul_of_pos_left hgap.2 hC).trans_eq
    (div_mul_cancel₀ _ (by positivity)))

theorem phase_transfer {P R : ℂ} {a b : ℝ} (hB : B ≠ 0)
    (h : B * phase (α*b) / phase b * R - B * phase (α*a) / phase a * P = 0) :
    R = phase ((1-α)*(b-a)) * P := by
  have he := sub_eq_zero.mp h
  rw [show (1-α)*(b-a) = b-a-(α*b-α*a) by ring,phase_sub,phase_sub,phase_sub]
  have ha := phase_ne a
  have hb := phase_ne b
  have hc := phase_ne (α*a)
  have hd := phase_ne (α*b)
  field_simp at he ⊢
  exact he

theorem trace_link [l.NeBot] (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hξ : Q.roots = ↑(List.ofFn ξ))
    (hinj : Function.Injective Γ)
    (hV : EndFrame l k Q t (rationalPart ξ t (weightedField Γ c)) α V B)
    (hp : ∀ m, Passage l (Γ m) t (a m) (θ m))
    (ha : Adjacent a i j) {P : ι → ℂ}
    (hP : ∀ m, Tendsto (fun r => bankTrace (weightedField Γ c) (Γ m) 1
      (crossingTime (Γ m) t r)) l (𝓝 (P m))) :
    P j - (-2*I)*(π:ℂ)*c j = phase ((1-α)*(a j-a i)) * P i := by
  have hl := arc_limit hγ hk hd hQ hm hq hξ hV hp ha
  have hR : Tendsto (fun r => bankTrace (weightedField Γ c) (Γ j) (-1)
      (crossingTime (Γ j) t r)) l (𝓝 (P j - (-2*I)*(π:ℂ)*c j)) := by
    refine ((hP j).sub_const _).congr' ?_
    filter_upwards [(hp j).cross] with r hr
    have h := bank_jump hγ hk hd hQ hm hq hξ hinj c hr.1.2.1 j
    dsimp only at h ⊢
    rw [←h,sub_sub_cancel]
  have h₁ := ((hp i).frame_limit (hγ i) hk hd hQ hm hV).mul (hP i)
  have h₂ := ((hp j).frame_limit (hγ j) hk hd hQ hm hV).mul hR
  exact phase_transfer hV.nonzero (tendsto_nhds_unique (h₂.sub h₁) hl)

end HeunSpectralTrees.Energy
