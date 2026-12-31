module

public import HeunSpectralTrees.WidthClosure.CompactTime

/-! # Local control of a continued seam on the compactified time axis -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.WidthClosure
open Set Filter Topology Geometry

variable {k : ℕ} {p : Marked k} {A B : Marked k → ℝ → ℂ} {γ δ : ℝ → ℂ}

structure EmbeddedBranch (p : Marked k) (γ : ℝ → ℂ) (A : Marked k → ℝ → ℂ) : Prop where
  value : A p = γ
  cont : ∀ s ∈ Ici (0 : ℝ), ContinuousAt (Function.uncurry A) (p,s)
  local_inj : ∀ s ∈ Ici (0 : ℝ), ∀ᶠ q : Marked k × ℝ × ℝ in 𝓝 (p,s,s),
    0 ≤ q.2.1 → 0 ≤ q.2.2 → A q.1 q.2.1 = A q.1 q.2.2 → q.2.1 = q.2.2
  far_inj : ∀ᶠ q : Marked k × ℝ × ℝ in 𝓝 p ×ˢ (atTop ×ˢ atTop),
    A q.1 q.2.1 = A q.1 q.2.2 → q.2.1 = q.2.2
  terminal : Tendsto (fun q : Marked k × ℝ => A q.1 q.2 / (Real.exp q.2 : ℂ))
    (𝓝 p ×ˢ atTop) (𝓝 (terminalCoefficient γ))

variable {ι : Type*} {l : Filter ι} {x : ι → Marked k} {s t : ι → ℝ}

theorem EmbeddedBranch.finite (ha : EmbeddedBranch p γ A) (hp : Tendsto x l (𝓝 p))
    {a : ℝ} (ha₀ : 0 ≤ a) (hs : Tendsto s l (𝓝 a)) :
    Tendsto (fun i => A (x i) (s i)) l (𝓝 (γ a)) := by
  rw [← ha.value]
  exact (ha.cont a ha₀).tendsto.comp (hp.prodMk_nhds hs)

theorem EmbeddedBranch.direction (ha : EmbeddedBranch p γ A) (hn : terminalCoefficient γ ≠ 0)
    (hp : Tendsto x l (𝓝 p)) (hs : Tendsto s l atTop) :
    Tendsto (fun i => unitDirection (A (x i) (s i))) l (𝓝 (terminalDirection γ)) := by
  have he := ha.terminal.comp (hp.prodMk hs)
  have ht := he.div (Complex.continuous_ofReal.continuousAt.tendsto.comp he.norm)
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn))
  exact ht.congr' (Eventually.of_forall fun i => unitDirection_div _ (Real.exp_pos (s i)))

theorem EmbeddedBranch.escape (ha : EmbeddedBranch p γ A) (hn : terminalCoefficient γ ≠ 0)
    (hp : Tendsto x l (𝓝 p)) (hs : Tendsto s l atTop) :
    Tendsto (fun i => ‖A (x i) (s i)‖) l atTop := by
  have he := (ha.terminal.comp (hp.prodMk hs)).norm
  have ht := Tendsto.pos_mul_atTop (norm_pos_iff.mpr hn) he (Real.tendsto_exp_atTop.comp hs)
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  simp only [Function.comp_apply,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),div_mul_cancel₀ _ (Real.exp_pos _).ne']

end HeunSpectralTrees.WidthClosure
