module

public import HeunSpectralTrees.Finite.HighOscillation
public import HeunSpectralTrees.Finite.HighAngularLimit

@[expose] public section

/-! # A one-ray limit and uniformly small relative derivatives suffice -/

namespace HeunSpectralTrees.Finite.High

open Velocity Real Set Filter Topology

noncomputable section

variable {k : ℕ} {x : Sectors k} {e : Equiv.Perm (Fin (k+1))}
    {f : StripField k} {G : ℝ → ℝ → ℂ} {a c : ℂ} {l : Filter ℝ}

def RelativeEnd (x : Sectors k) (f : StripField k) (l : Filter ℝ) :=
  ∀ ε > 0, ∀ᶠ t in l, ∀ i φ, φ ∈ Ioo (0:ℝ) (2*π/k) →
    ‖jet x f i t φ + f i (x.s t) φ‖ ≤ ε*‖f i (x.s t) φ‖

def spun (G : ℝ → ℝ → ℂ) (t y : ℝ) := Complex.exp (Complex.I*y)*G t y

theorem norm_spun (G : ℝ → ℝ → ℂ) (t y : ℝ) : ‖spun G t y‖ = ‖G t y‖ := by
  simp [spun,Complex.norm_exp]

theorem dist_spun (G : ℝ → ℝ → ℂ) (t y : ℝ) (c : ℂ) :
    dist c (spun G t y) = dist (c*phaseFactor (-1) y) (G t y) := by
  have he : phaseFactor (-1) y * Complex.exp (Complex.I*y) = 1 := by
    simp [phaseFactor,← Complex.exp_add]
  rw [dist_eq_norm,dist_eq_norm,← one_mul ‖c-spun G t y‖,← phaseFactor_norm (-1) y,
    ← norm_mul,mul_sub,spun,← mul_assoc,he,one_mul,mul_comm _ c]

theorem SectorMap.rotated_bound (h : SectorMap x e a f G) (hf : Cauchy x f)
    {t φ ε : ℝ} (i : Fin (k+1)) (hφ : φ ∈ Ioo (0:ℝ) (2*π/k))
    (he : ‖jet x f (e i) t φ + f (e i) (x.s t) φ‖ ≤ ε*‖f (e i) (x.s t) φ‖) :
    DifferentiableAt ℝ (spun G t) (theta x e i φ t) ∧
    ‖deriv (spun G t) (theta x e i φ t)‖ ≤ ε*‖spun G t (theta x e i φ t)‖ := by
  let y := theta x e i φ t
  have hg : DifferentiableAt ℝ (G t) y :=
    (((h.smooth i t φ hφ).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq y
      ((hasDerivAt_const _ t).prodMk (hasDerivAt_id' _)) rfl).differentiableAt
  have hd := (((hasDerivAt_id' y).ofReal_comp.const_mul Complex.I).cexp).fun_mul hg.hasDerivAt
  refine ⟨hd.differentiableAt,?_⟩
  have h' : deriv (spun G t) y = Complex.exp (Complex.I*y)*Complex.I*
      ((↑(exp t):ℂ)*a)*(jet x f (e i) t φ + f (e i) (x.s t) φ) := by
    refine hd.deriv.trans ?_
    dsimp [y]
    rw [h.angular hf i t hφ,h.value i t φ (Ioo_subset_Icc_self hφ)]
    ring
  rw [norm_spun,h.value i t φ (Ioo_subset_Icc_self hφ),h',norm_mul,norm_mul,
    norm_mul,Complex.norm_I,Complex.norm_exp,Complex.I_mul_re,Complex.ofReal_im,
    neg_zero,exp_zero,one_mul,one_mul,norm_mul ((↑(exp t):ℂ)*a),mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

theorem SectorMap.spun_limit (h : SectorMap x e a f G) (hf : Cauchy x f)
    (he : RelativeEnd x f l) (h₀ : Tendsto (fun t => G t 0) l (𝓝 c)) :
    TendstoUniformlyOn (spun G) (fun _ => c) l (Icc 0 (2*π)) := by
  apply arc_limit turn_pos
  · intro t
    have hc : Continuous (G t) := h.lip.continuous.comp (continuous_const.prodMk continuous_id)
    unfold spun
    fun_prop
  · intro ε hε
    filter_upwards [he ε hε] with t ht
    obtain ⟨s,hs⟩ := sector_cover x e t
    refine ⟨s,?_⟩
    intro y hy hy'
    obtain ⟨i,φ,hφ,rfl⟩ := hs y hy hy'
    exact h.rotated_bound hf i hφ (ht _ _ hφ)
  simpa [spun] using h₀

end
end HeunSpectralTrees.Finite.High
