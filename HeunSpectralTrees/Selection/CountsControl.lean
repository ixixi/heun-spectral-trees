module

public import HeunSpectralTrees.Selection.CountsFixed

/-!
# Uniform comparison of varying arcs on the compactified time interval
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

open MeasureTheory HeunSpectralTrees.Periods
open scoped Real Classical

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ δ : ℝ → ℂ} {μ : ProbabilityMeasure ℂ}

variable {E : Type*} [TopologicalSpace E] {p : E} {A : E → ℝ → ℂ} {b : E → ℂ}

theorem uniform_ray_property {P : E → ℝ → Prop}
    (h₁ : ∀ s ∈ Ici (0:ℝ), ∀ᶠ u in 𝓝 (p,s), P u.1 u.2)
    (h₂ : ∀ᶠ u in 𝓝 p ×ˢ atTop, P u.1 u.2) :
    ∀ᶠ q in 𝓝 p, ∀ s ∈ Ici (0:ℝ), P q s := by
  obtain ⟨V,hV,U,hU,h⟩ := eventually_prod_iff.mp h₂
  obtain ⟨R,hR⟩ := mem_atTop_sets.mp hU
  have hc := isCompact_Icc.eventually_forall_of_forall_eventually (P:=P)
    (fun s (hs : s ∈ Icc 0 R) ↦ h₁ s hs.1)
  filter_upwards [hc,hV] with q hq hq' s hs
  rcases le_total s R with h'|h'
  · exact hq s ⟨hs,h'⟩
  exact h hq' (hR s h')

structure RayMotion (A : E → ℝ → ℂ) (p : E) (γ : ℝ → ℂ) (b : E → ℂ) : Prop where
  base : A p = γ
  point : ∀ s ∈ Ici (0:ℝ), ContinuousAt (Function.uncurry A) (p,s)
  edge : ∀ᶠ q in 𝓝 p, Continuous (A q) ∧ ∀ s ≤ (0:ℝ), A q s = A q 0
  far : Tendsto (fun u : E × ℝ ↦ A u.1 u.2 / (Real.exp u.2:ℂ))
    (𝓝 p ×ˢ atTop) (𝓝 (terminalCoefficient γ))
  normed : ∀ᶠ q in 𝓝 p, Tendsto (fun s ↦ A q s / (Real.exp s:ℂ)) atTop (𝓝 (b q))
  varying : Tendsto b (𝓝 p) (𝓝 (terminalCoefficient γ))

theorem moving_offset {ι : Type*} {l : Filter ι} {Z V : ι → ℂ} {s : ι → ℝ}
    {u z : ℂ} (hV : Tendsto (fun i ↦ V i / (Real.exp (s i):ℂ)) l (𝓝 u))
    (hs : Tendsto s l atTop) (hz : Tendsto Z l (𝓝 z)) :
    Tendsto (fun i ↦ (V i - Z i) / (Real.exp (s i):ℂ)) l (𝓝 u) := by
  have h₀ : Tendsto (fun i ↦ Z i / (Real.exp (s i):ℂ)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact hz.norm.div_atTop (Real.tendsto_exp_atTop.comp hs)
  simpa only [sub_div,sub_zero] using hV.sub h₀

theorem RayMotion.avoid (h : RayMotion A p γ b) (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) {w : ℂ} (hw : w ∉ range γ) :
    ∀ᶠ q in 𝓝 (p,w), ∀ s ∈ Ici (0:ℝ),
      (A q.1 s - q.2) / (γ s - w) ∈ Complex.slitPlane := by
  have hn (s) : γ s - w ≠ 0 := sub_ne_zero.mpr (fun e ↦ hw ⟨s,e⟩)
  apply uniform_ray_property
  · intro s hs
    have ht : Tendsto (fun u : (E × ℂ) × ℝ ↦ A u.1.1 u.2) (𝓝 ((p,w),s)) (𝓝 (γ s)) := by
      simpa only [Function.comp_def,Function.uncurry,h.base] using
        (h.point s hs).tendsto.comp
          (((continuous_fst.fst).prodMk continuous_snd).tendsto ((p,w),s))
    have hu := (ht.sub (continuous_fst.snd.tendsto _)).div
      ((hγ.2.1.comp continuous_snd).continuousAt.tendsto.sub_const w) (hn s)
    dsimp only [Function.comp_apply] at hu
    rw [div_self (hn s)] at hu
    exact hu.eventually (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
  obtain ⟨hn₀,hlim,_⟩ := hγ.terminal_limit hk hd hQ hm
  let L := 𝓝 (p,w) ×ˢ (atTop : Filter ℝ)
  have h₁ : Tendsto (fun u : (E × ℂ) × ℝ ↦ u.1.1) L (𝓝 p) :=
    continuous_fst.continuousAt.tendsto.comp tendsto_fst
  have h₂ : Tendsto (fun u : (E × ℂ) × ℝ ↦ u.1.2) L (𝓝 w) :=
    continuous_snd.continuousAt.tendsto.comp tendsto_fst
  have hs : Tendsto Prod.snd L atTop := tendsto_snd
  have hx := moving_offset (V:=fun u : (E × ℂ) × ℝ ↦ A u.1.1 u.2)
    (h.far.comp (h₁.prodMk hs)) hs h₂
  have hy := moving_offset (V:=fun u : (E × ℂ) × ℝ ↦ γ u.2)
    (hlim.comp hs) hs (tendsto_const_nhds (x:=w))
  have hz := hx.div hy hn₀
  rw [div_self hn₀] at hz
  filter_upwards [hz.eventually (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)]
    with u hu
  dsimp only [Pi.div_apply] at hu
  rwa [div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')] at hu

end HeunSpectralTrees.Selection
