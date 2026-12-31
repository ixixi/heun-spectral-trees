module

public import HeunSpectralTrees.Main.RayTraceEnds
public import HeunSpectralTrees.Main.RayAngular
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Transport between neighboring rays along a transversal circle -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Geometry Polynomial Set Filter Topology Complex

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {ξ : Fin (k+1) → ℂ}
variable {ι : Type*} [Fintype ι] {Γ : ι → ℝ → ℂ} {a b r σ s u : ℝ} {V : ℝ → ℂ}

theorem cross_limit (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hξ : Q.roots = ↑(List.ofFn ξ)) (c : ι → ℂ)
    (i : ι) (hs : 0 < s) (he : turnPoint t r a = Γ i s)
    (hp : 0 < (departureRatio t (Γ i) s).re)
    (hn : σ ≠ 0) (hv : ContinuousAt V a) :
    let F := weightedField Γ c
    Tendsto (fun x => V (a+σ*x) * F (turnPoint t r (a+σ*x))) (𝓝[>] 0)
      (𝓝 (V a / deriv (Γ i) s * bankTrace F (Γ i) σ s)) := by
  intro F
  obtain ⟨W,B,G,L,R,h⟩ := bank_chart hγ hk hd hQ hm hq hξ c hs i
  have h₁ : HasDerivAt (fun x : ℝ => a+σ*x) σ 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul σ).const_add a
  have h₂ := (turn_deriv t r a).scomp_of_eq 0 h₁ (by simp)
  rw [Complex.real_smul,mul_comm] at h₂
  have hn' := (hγ i).velocity_ne_zero hk hd hQ hm hs
  have h₃ : 0 < σ * ((turnPoint t r a-t)*I*σ / deriv (Γ i) s).im := by
    rw [he,show (Γ i s-t)*I*σ / deriv (Γ i) s =
      (departureRatio t (Γ i) s*I)*(σ:ℂ) by unfold departureRatio; ring,
      mul_im,ofReal_im,ofReal_re,mul_zero,zero_add,mul_I_im]
    convert mul_pos (sq_pos_of_ne_zero hn) hp using 1
    ring
  have ht := h.transverse (hγ i).2.1 h₂ (by simpa using he) h₃
  have hu : Tendsto (fun x => a+σ*x) (𝓝[>] 0) (𝓝 a) := by
    have h₀ := h₁.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h₀
  rw [bankTrace,← mul_assoc,div_mul_cancel₀ _ hn']
  exact (hv.tendsto.comp hu).mul ht

theorem cross_bound (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hξ : Q.roots = ↑(List.ofFn ξ)) (c : ι → ℂ)
    (i j : ι) (hs : 0 < s) (hu : 0 < u) (hr : 0 < r)
    (hi : turnPoint t r a = Γ i s) (hj : turnPoint t r b = Γ j u)
    (hp : 0 < (departureRatio t (Γ i) s).re) (hp' : 0 < (departureRatio t (Γ j) u).re)
    (hab : a < b) (ha : ∀ θ ∈ Ioo a b, ∀ i, turnPoint t r θ ∉ range (Γ i))
    (hz : ∀ θ, Q.eval (turnPoint t r θ) ≠ 0)
    (hv : Differentiable ℝ V)
    (he : ∀ θ, V θ ^ k * (turnPoint t r θ-t) = Q.eval (turnPoint t r θ))
    {C : ℝ} (hC : ∀ θ, ‖V θ‖ * ‖rationalPart ξ t (weightedField Γ c) (turnPoint t r θ)‖ * r ≤ C) :
    let F := weightedField Γ c
    ‖V b / deriv (Γ j) u * bankTrace F (Γ j) (-1) u -
      V a / deriv (Γ i) s * bankTrace F (Γ i) 1 s‖ ≤ C * (b-a) := by
  intro F
  let D := rationalPart ξ t F
  let f := fun θ => V θ * F (turnPoint t r θ)
  let g := fun θ => V θ * D (turnPoint t r θ) * deriv (turnPoint t r) θ
  have hu' := cross_limit hγ hk hd hQ hm hq hξ c i hs hi hp one_ne_zero (hv a).continuousAt
  have hv' := cross_limit hγ hk hd hQ hm hq hξ c j hu hj hp' (neg_ne_zero.mpr one_ne_zero)
    (hv b).continuousAt
  simp only [one_mul] at hu'
  simp only [neg_one_mul,← sub_eq_add_neg] at hv'
  refine angular_bound (f := f) (g := g) hab ?_ ?_ hu' hv'
  · intro θ hθ
    have ht := sub_ne_zero.mp (norm_pos_iff.mp ((turn_radius t θ hr).symm ▸ hr :
      0 < ‖turnPoint t r θ-t‖))
    exact angular_field hγ hk hd hQ hm hq hξ c ht (hz θ) (ha θ hθ)
      (turn_deriv t r θ).differentiableAt (hv θ) (Eventually.of_forall he)
  intro θ _
  unfold g
  rw [norm_mul,norm_mul,(turn_deriv t r θ).deriv,norm_mul,norm_I,mul_one,turn_radius t θ hr]
  exact hC θ

end HeunSpectralTrees.Energy
