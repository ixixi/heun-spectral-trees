module

public import HeunSpectralTrees.Selection.GlueBranchPatch
public import HeunSpectralTrees.Selection.GlueApexPhase
public import HeunSpectralTrees.Selection.GlueLocalIso

/-!
# The unique continuous extension of the unfolding to both seams
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z : ℂ} {s : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G P : ℂ → ℂ}

theorem Unfolding.continuous_extension (hp : Unfolding k a (seamWidth Γ) (pairSector Γ) G P)
    (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G)
    (hn : Tendsto P (𝓝[pairSector Γ] t) (𝓝 1)) :
    ContinuousOn (extendFrom (pairSector Γ) P) (closure (pairSector Γ)) := by
  apply continuousOn_extendFrom Subset.rfl
  intro z hz
  rcases h.border hz with hi|rfl|⟨i,s,hs,rfl⟩
  · exact ⟨_,hp.analytic.continuousOn _ hi⟩
  · exact ⟨_,hn⟩
  · obtain ⟨_,_,_,_,_,_,ht⟩ := hp.seam_branch h hd i hs
    exact ⟨_,ht⟩

theorem Unfolding.boundary_power (hp : Unfolding k a (seamWidth Γ) (pairSector Γ) G P)
    (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G)
    (hn : Tendsto P (𝓝[pairSector Γ] t) (𝓝 1)) (i : Bool) (hs : 0 ≤ s) :
    extendFrom (pairSector Γ) P (Γ i s) ^ (k-1) =
      modelMap k (seamWidth Γ) i (s:ℂ) ^ (k-1) := by
  rcases hs.eq_or_lt with he|he
  · subst s
    rw [(h.ray i).1 _ le_rfl,extendFrom_eq h.mark_closure hn,Complex.ofReal_zero,modelMap_zero]
  obtain ⟨_,b,_,hb,_,_,ht⟩ := hp.seam_branch h hd i he
  rw [extendFrom_eq (h.edge i s he).1 ht,mul_pow,hb,one_mul]

theorem Unfolding.boundary (hp : Unfolding k a (seamWidth Γ) (pairSector Γ) G P)
    (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G)
    (hn : Tendsto P (𝓝[pairSector Γ] t) (𝓝 1)) (i : Bool) (hs : 0 ≤ s) :
    extendFrom (pairSector Γ) P (Γ i s) = modelMap k (seamWidth Γ) i (s:ℂ) := by
  let M := modelMap k (seamWidth Γ) i
  have hm (u : ℝ) := modelMap_on_line h.order h.width.1.1 i u
  have hmap : MapsTo (Γ i) (Ici (0:ℝ)) (closure (pairSector Γ)) := by
    intro u _
    rcases le_or_gt u 0 with hu|hu
    · rw [(h.ray i).1 _ hu]
      exact h.mark_closure
    exact (h.edge i u hu).1
  have hc := (hp.continuous_extension h hd hn).comp
    (h.ray i).2.1.continuousOn hmap
  have hM : ContinuousOn (fun x : ℝ ↦ M x) (Ici 0) := fun x _ ↦
    ((hm x).1.continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  obtain ⟨b,_,he⟩ := constant_root_ratio (Nat.sub_pos_of_lt h.order)
    isPreconnected_Ici nonempty_Ici hc hM (fun x _ ↦ (hm x).2)
    (fun x hx ↦ hp.boundary_power h hd hn i hx)
  have hb := he 0 le_rfl
  simp only [Function.comp_apply,(h.ray i).1 _ le_rfl,extendFrom_eq h.mark_closure hn,
    Complex.ofReal_zero,M,modelMap_zero,mul_one] at hb
  simpa only [Function.comp_apply,M,hb.symm,one_mul] using he s hs

theorem Unfolding.seam_exact (hp : Unfolding k a (seamWidth Γ) (pairSector Γ) G P)
    (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G)
    (hn : Tendsto P (𝓝[pairSector Γ] t) (𝓝 1)) (i : Bool) (hs : 0 < s) :
    ∃ F, lineChart (Γ i) s F ∧
      (∀ᶠ y in 𝓝 (Γ i s), flatBranch k (rootPolynomial ξ) t F y) ∧
      ∀ᶠ y in 𝓝[pairSector Γ] (Γ i s),
        P y = modelMap k (seamWidth Γ) i (F y) := by
  obtain ⟨F,b,hf,_,h₁,h₂,h₃⟩ := hp.seam_branch h hd i hs
  have hb : b = 1 := by
    apply mul_right_cancel₀ (modelMap_on_line h.order h.width.1.1 i s).2
    rw [one_mul,← extendFrom_eq (h.edge i _ hs).1 h₃,hp.boundary h hd hn i hs.le]
  refine ⟨F,hf,h₁,?_⟩
  simpa only [hb,one_mul] using h₂

end HeunSpectralTrees.Selection
