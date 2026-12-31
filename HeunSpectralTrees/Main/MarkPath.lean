module

public import HeunSpectralTrees.Selection.BarrierSection
public import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Analytic.Constructions

/-! # Analytic arcs in a regular fibre with a prescribed tangent -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Transfer
open Selection Set Filter Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [CompleteSpace E] [CompleteSpace F]
    {A : E → F} {p v : E}

theorem fibre_path (ha : AnalyticAt ℂ A p) (hs : Function.Surjective (fderiv ℂ A p))
    (hv : fderiv ℂ A p v = 0) :
    ∃ f : ℂ → E, f 0 = p ∧ AnalyticAt ℂ f 0 ∧ HasDerivAt f v 0 ∧
      ∀ᶠ z in 𝓝 0, A (f z) = A p := by
  obtain ⟨G,h₀,hg,hl,hr⟩ := analytic_fibre_section ha hs
  let g := fun x => G (x,A p)
  have hga : AnalyticAt ℂ g p :=
    hg.comp (f := fun x => (x,A p)) (analyticAt_id.prod analyticAt_const)
  have hf : ∀ᶠ x in 𝓝 p, A (g x) = A p := by
    have ht : ContinuousAt (fun x => (x,A p)) p := continuousAt_id.prodMk_nhds continuousAt_const
    exact ht.eventually hr
  let d := fderiv ℂ G (p,A p)
  have hd : HasFDerivAt G d (p,A p) := hg.differentiableAt.hasFDerivAt
  have hx := hasFDerivAt_id (𝕜 := ℂ) p
  have h₁ := hd.comp (f := fun x => (x,A x)) p (hx.prodMk ha.differentiableAt.hasFDerivAt)
  have h₂ := hd.comp (f := fun x => (x,A p)) p (hx.prodMk (hasFDerivAt_const (A p) p))
  have h₃ : d (v,fderiv ℂ A p v) = v := DFunLike.congr_fun
    ((h₁.congr_of_eventuallyEq (Filter.EventuallyEq.symm hl)).unique hx) v
  rw [hv] at h₃
  let L := fun z : ℂ => p+z • v
  have hL : L 0 = p := by simp [L]
  have hLa : AnalyticAt ℂ L 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hLd : HasDerivAt L v 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add p
  refine ⟨g ∘ L,by rw [Function.comp_apply,hL];exact h₀,
    (show AnalyticAt ℂ g (L 0) by rwa [hL]).comp hLa,?_,?_⟩
  · have hgd := h₂.comp_hasDerivAt_of_eq 0 hLd hL.symm
    change HasDerivAt (g ∘ L) (d (v,0)) 0 at hgd
    rwa [h₃] at hgd
  · have ht := hLa.continuousAt.tendsto
    rw [hL] at ht
    exact ht.eventually hf

variable {ι : Type*} [Finite ι] {f : ℂ → ι → ℂ} {u : ι → ℂ}

theorem path_separates (hd : HasDerivAt f u 0)
    (hs : ∀ i j, i ≠ j → f 0 i = f 0 j → u i ≠ u j) :
    ∀ᶠ z in 𝓝[≠] 0, Function.Injective (f z) := by
  unfold Function.Injective
  simp only [eventually_all]
  intro i j
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ _ => hij
  have hf : HasDerivAt (fun z => f z i - f z j) (u i-u j) 0 :=
    (hasDerivAt_pi.mp hd i).sub (hasDerivAt_pi.mp hd j)
  have hn : ∀ᶠ z in 𝓝[≠] 0, f z i - f z j ≠ 0 := by
    by_cases h : f 0 i = f 0 j
    · have ht := hf.tendsto_nhdsNE (sub_ne_zero.mpr (hs i j hij h))
      simp only [sub_self,h] at ht
      exact ht.eventually self_mem_nhdsWithin
    · exact (hf.continuousAt.eventually_ne (sub_ne_zero.mpr h)).filter_mono nhdsWithin_le_nhds
  exact hn.mono fun _ h e => False.elim (h (sub_eq_zero.mpr e))

end HeunSpectralTrees.Transfer
