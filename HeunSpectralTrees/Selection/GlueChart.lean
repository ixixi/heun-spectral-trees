module

public import HeunSpectralTrees.Selection.GlueClosedMap

/-!
# A normalized unfolding on the closed physical sector
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a D z : ℂ} {s : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G P F K : ℂ → ℂ}

structure Developed (k : ℕ) (t a : ℂ) (Γ : Bool → ℝ → ℂ) (G P : ℂ → ℂ) : Prop where
  unfolding : Unfolding k a (seamWidth Γ) (pairSector Γ) G P
  continuous : ContinuousOn P (closure (pairSector Γ))
  apex : P t = 1

theorem ApexLines.developed (h : ApexLines k F G Γ D) (hγ : AdjacentPair ξ t Γ)
    (ha : ApexChart ξ t F G)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B K) :
    ∃ P, Developed k t a Γ K P ∧ ∀ᶠ w in leftEnd, w.im ∈ Ioo 0 (flatGap k) →
        P (wedgeInverse k G D w) = modelMap k (seamWidth Γ) false (Complex.exp w) := by
  obtain ⟨P,hp,hn,hw⟩ := h.normalized_unfolding hγ ha hd
  let Q := extendFrom (pairSector Γ) P
  have he : ∀ x ∈ pairSector Γ, Q x = P x := extendFrom_extends hp.analytic.continuousOn
  have hl (x) (hx : x ∈ pairSector Γ) : Q =ᶠ[𝓝 x] P := by
    filter_upwards [hγ.open_sector.mem_nhds hx] with z hz
    exact he _ hz
  have hq : Unfolding k a (seamWidth Γ) (pairSector Γ) K Q := by
    refine ⟨fun x hx ↦ (hp.analytic x hx).congr (hl x hx).symm,
      (he a hd.tip).trans hp.tip,?_,?_⟩
    · rw [(hl a hd.tip).deriv_eq] 
      exact hp.regular
    · intro z hz
      rw [he _ hz,hp.power z hz]
  refine ⟨Q,⟨hq,hp.continuous_extension hγ hd hn,extendFrom_eq hγ.mark_closure hn⟩,?_⟩
  filter_upwards [hw,h.radius_model hγ ha hd] with w hw₁ hw₂ hi
  rw [he _ (hw₂ hi).1,hw₁ hi]

theorem Developed.limit (hp : Developed k t a Γ G P) (h : AdjacentPair ξ t Γ) :
    Tendsto P (𝓝[pairSector Γ] t) (𝓝 1) := by
  rw [← hp.apex]
  exact (hp.continuous t h.mark_closure).mono subset_closure

theorem Developed.boundary (hp : Developed k t a Γ G P) (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G)
    (i : Bool) (hs : 0 ≤ s) : P (Γ i s) = modelMap k (seamWidth Γ) i (s:ℂ) := by
  rcases hs.eq_or_lt with hs|hs
  · subst s
    rw [(h.ray i).1 _ le_rfl,hp.apex,Complex.ofReal_zero,modelMap_zero]
  have hx := (h.edge i s hs).1
  have hl := (hp.continuous (Γ i s) hx).mono subset_closure
  exact (extendFrom_eq hx hl.tendsto).symm.trans (hp.unfolding.boundary h hd (hp.limit h) i hs.le)

theorem Developed.radius (hp : Developed k t a Γ G P) (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G)
    (hz : z ∈ closure (pairSector Γ)) :
    closedRadius k a (pairSector Γ) G z =
      (‖P z‖^(k-1)*‖wedgeTip k (seamWidth Γ)‖^k)^((k:ℝ)⁻¹) := by
  let f := fun x ↦ (‖P x‖^(k-1)*‖wedgeTip k (seamWidth Γ)‖^k)^((k:ℝ)⁻¹)
  have hf : ContinuousOn f (closure (pairSector Γ)) :=
    ((hp.continuous.norm.pow _).mul continuousOn_const).rpow_const
      (fun _ _ ↦ Or.inr (inv_nonneg.mpr (Nat.cast_nonneg _)))
  have he : EqOn (closedRadius k a (pairSector Γ) G) f (pairSector Γ) := by
    intro x hx
    have hn := congrArg norm (hp.unfolding.power x hx)
    simp only [norm_mul,norm_pow,norm_neg] at hn
    rw [hd.radius_inner h.pos hx,tipRadius,← hn]
  exact he.of_subset_closure (h.radius_closed hd) hf subset_closure Subset.rfl hz

end HeunSpectralTrees.Selection
