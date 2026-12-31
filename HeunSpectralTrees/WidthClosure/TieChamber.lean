module

public import HeunSpectralTrees.WidthClosure.Transfer
public import HeunSpectralTrees.Selection.JointWinner

/-! # End positions on a common face of the chambers of strict winners -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.WidthClosure
open Set Filter Topology Geometry Selection

variable {k : ℕ} {ι : Type*} [Fintype ι] {X : Fin (k+1) → ℂ}

theorem chamber_limit (hk : 2 ≤ k) {f : (ι → ℂ) → Fin (k+1) → ℂ} {p : ι → ℂ}
    (hd : divisorProduct (f p) ≠ 0) (hc : ContinuousAt f p)
    (he : ∀ i j, (p i).re = (p j).re)
    (hw : ∀ᶠ q in 𝓝 p, ∀ i, wins i q → rayEnds (f q) = {Complex.exp (q i)}) (i : ι) :
    Complex.exp (p i) ∈ rayEnds (f p) := by
  have hw' : p ∈ closure {q | wins i q} := by
    apply winner_closure (A := id) analyticAt_id _ he i
    rw [fderiv_id]
    exact Function.surjective_id
  have hh : p ∈ closure {q | Complex.exp (q i) ∈ rayEnds (f q)} := by
    apply mem_closure_iff_frequently.mpr
    exact ((mem_closure_iff_frequently.mp hw').and_eventually hw).mono
      fun q h => (show Complex.exp (q i) ∈ rayEnds (f q) by rw [h.2 i h.1];exact rfl)
  obtain ⟨q,hq,ht⟩ := mem_closure_iff_seq_limit.mp hh
  have h (n : ℕ) : ∃ γ, RayAt (f (q n),(0:ℂ)) γ ∧
      terminalCoefficient γ = Complex.exp (q n i) := hq n
  choose γ hr hexp using h
  exact end_at_limit hk (hc.tendsto.comp ht) (regular_multiplicity hk (divisor_ne_zero.mp hd).2)
    hr (((tendsto_pi_nhds.mp ht) i).cexp.congr (fun n => (hexp n).symm))

theorem face_section (hk : 2 ≤ k) {A : (Fin (k+1) → ℂ) → ι → ℂ}
    (hd : divisorProduct X ≠ 0) (ha : AnalyticAt ℂ A X)
    (hs : Function.Surjective (fderiv ℂ A X))
    (hw : ∀ᶠ Y in 𝓝 X, ∀ i, wins i (A Y) → rayEnds Y = {Complex.exp (A Y i)}) :
    ∃ f : (ι → ℂ) → Fin (k+1) → ℂ, f (A X) = X ∧ AnalyticAt ℂ f (A X) ∧
      ∀ᶠ q in 𝓝 (A X), divisorProduct (f q) ≠ 0 ∧
        ((∀ i j, (q i).re = (q j).re) → ∀ i, Complex.exp (q i) ∈ rayEnds (f q)) := by
  obtain ⟨G,h₀,hg,_,hr⟩ := analytic_fibre_section ha hs
  let f := fun q => G (X,q)
  have hf : AnalyticAt ℂ f (A X) := hg.comp (f := fun q => (X,q)) (analyticAt_const.prod analyticAt_id)
  have ht : Tendsto f (𝓝 (A X)) (𝓝 X) := by simpa only [show f (A X) = X from h₀] using hf.continuousAt.tendsto
  have hg' : ∀ᶠ q in 𝓝 (A X), A (f q) = q :=
    ((tendsto_const_nhds (x := X)).prodMk_nhds tendsto_id).eventually hr
  have hp : ∀ᶠ q in 𝓝 (A X), ∀ i, wins i q → rayEnds (f q) = {Complex.exp (q i)} := by
    filter_upwards [ht.eventually hw,hg'] with q h h'
    rw [h'] at h
    exact h
  refine ⟨f,h₀,hf,?_⟩
  filter_upwards [ht.eventually ((divisor_analytic X).continuousAt.eventually_ne hd),
    hf.eventually_analyticAt,eventually_eventually_nhds.mpr hp] with q hd' ha' hw'
  exact ⟨hd',fun he => chamber_limit hk hd' ha'.continuousAt he hw'⟩

end HeunSpectralTrees.WidthClosure
