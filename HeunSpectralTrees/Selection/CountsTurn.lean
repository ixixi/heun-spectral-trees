module

public import HeunSpectralTrees.Selection.CountsControl

/-!
# Joint continuity of the turn away from a continued ray
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

open MeasureTheory HeunSpectralTrees.Periods
open scoped Real Classical

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ δ : ℝ → ℂ} {μ : ProbabilityMeasure ℂ}

variable {E : Type*} [TopologicalSpace E] {p : E} {A : E → ℝ → ℂ} {b : E → ℂ}
    {w z v : ℂ} {η : ℝ → ℂ}

theorem turn_compare (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hw : w ∉ range γ)
    (hc : Continuous η) (hv : Tendsto (fun s ↦ η s / (Real.exp s:ℂ)) atTop (𝓝 v))
    (hl : v / terminalCoefficient γ ∈ Complex.slitPlane)
    (hu : ∀ s ∈ Ici (0:ℝ), (η s-z)/(γ s-w) ∈ Complex.slitPlane) :
    turnValue η z = turnValue γ w + (v / terminalCoefficient γ).arg -
      ((η 0-z)/(γ 0-w)).arg := by
  let u (s) := (η s-z)/(γ s-w)
  obtain ⟨A,hA,hf,hlim⟩ := turnValue_spec hγ hk hd hQ hm hw
  have hn (s) : γ s - w ≠ 0 := sub_ne_zero.mpr fun he ↦ hw ⟨s,he⟩
  have huc : Continuous u :=
    (hc.sub continuous_const).div (hγ.2.1.sub continuous_const) hn
  have harg := Complex.continuousOn_arg.comp huc.continuousOn hu
  obtain ⟨hn₀,h₁,_⟩ := hγ.terminal_limit hk hd hQ hm
  have ht : Tendsto u atTop (𝓝 (v / terminalCoefficient γ)) := by
    have hi := moving_offset (V:=η) hv tendsto_id (tendsto_const_nhds (x:=z))
    have hj := moving_offset (V:=γ) h₁ tendsto_id (tendsto_const_nhds (x:=w))
    apply (hi.div hj hn₀).congr'
    exact Eventually.of_forall fun s ↦
      div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos s).ne') _ _
  apply turnValue_eq
  refine ⟨fun s ↦ A s + (u s).arg,hA.add harg,?_,?_⟩
  · intro s hs
    change unitDirection (η s-z) = phase _
    rw [phase_add,phase_arg (Complex.slitPlane_ne_zero (hu s hs)),
      show phase (A s) = unitDirection (γ s-w) from (hf s hs).symm,← unitDirection_mul]
    rw [show (γ s-w)*u s = η s-z from mul_div_cancel₀ _ (hn s)]
  have ha := (Complex.continuousAt_arg hl).tendsto.comp ht
  have he := hlim.add ha
  convert! he using 2
  unfold u
  ring

theorem RayMotion.turn (h : RayMotion A p γ b) (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hw : w ∉ range γ) :
    (∀ᶠ q in 𝓝 (p,w), q.2 ∉ range (A q.1)) ∧
    Tendsto (fun q : E × ℂ ↦ turnValue (A q.1) q.2) (𝓝 (p,w)) (𝓝 (turnValue γ w)) := by
  have hu := h.avoid hγ hk hd hQ hm hw
  have hf := continuous_fst.tendsto (p,w)
  have hc := hf.eventually h.edge
  constructor
  · filter_upwards [hu,hc] with q hq hq'
    rintro ⟨s,hs⟩
    have hn (t) (ht : 0 ≤ t) : A q.1 t ≠ q.2 := by
      intro e
      apply Complex.slitPlane_ne_zero (hq t ht)
      rw [e,sub_self,zero_div]
    rcases le_total 0 s with h₁|h₁
    · exact hn _ h₁ hs
    · exact hn 0 le_rfl ((hq'.2 s h₁).symm.trans hs)
  have hn := (hγ.terminal_limit hk hd hQ hm).1
  have hb : Tendsto (fun q : E × ℂ ↦ b q.1 / terminalCoefficient γ) (𝓝 (p,w)) (𝓝 1) :=
    by simpa only [div_self hn,Function.comp_def] using
      (h.varying.comp hf).div_const (terminalCoefficient γ)

  have h₀ : Tendsto (fun q : E × ℂ ↦ A q.1 0) (𝓝 (p,w)) (𝓝 (γ 0)) := by
    simpa only [Function.comp_def,Function.uncurry,h.base] using
      (h.point 0 le_rfl).tendsto.comp ((continuous_fst.prodMk continuous_const).tendsto (p,w))
  have hn' : γ 0 - w ≠ 0 := sub_ne_zero.mpr (fun e ↦ hw ⟨0,e⟩)
  have ha := (h₀.sub (continuous_snd.tendsto _)).div_const (γ 0-w)
  dsimp only at ha
  rw [div_self hn'] at ha
  have ht := ((tendsto_const_nhds (x:=turnValue γ w)).add
    ((Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp hb)).sub
    ((Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp ha)
  rw [Complex.arg_one,add_zero,sub_zero] at ht
  apply ht.congr'
  filter_upwards [hu,hc,hf.eventually h.normed,
    hb.eventually (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)]
    with q hq hq' he he'
  exact (turn_compare hγ hk hd hQ hm hw hq'.1 he he' hq).symm

end HeunSpectralTrees.Selection
