module

public import HeunSpectralTrees.Main.MarkDifferential
public import HeunSpectralTrees.Main.MarkWinner

/-! # Recovering the full first variation whenever a continued branch is active -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Transfer
open Selection Geometry Set Filter Topology Complex
open scoped Classical
variable {k : ℕ} {p : Marked k} {ι : Type*} [Fintype ι] {F : ι → Marked k → ℂ}

theorem chart_variation (hk : 0 < k) (hr : RegularMark p) (h : ∀ᶠ q in 𝓝 p, Chart F q)
    (i : ι) {γ : ℝ → ℂ} (hγ : RayAt p γ) (he : exp (F i p) = terminalCoefficient γ) :
    FirstVariation p γ (F i) := by
  have : Finite {γ // RayAt p γ} := (shortestRay_count hk (natDegree_rootPolynomial p.1)
    (monic_rootPolynomial _) hr.1 hr.2).2.1
  let := Fintype.ofFinite {γ // RayAt p γ}
  let j : {γ // RayAt p γ} := ⟨γ,hγ⟩
  obtain ⟨B,hB,hβ,hv,hd⟩ := local_chart hk hr
  have h₀ := h.self_of_nhds
  have hb := hB.self_of_nhds
  have hA : AnalyticAt ℂ (fun q i => B i q) p := AnalyticAt.pi hb.analytic
  have hsep : ∀ᶠ q in 𝓝 p, ∀ l, exp (F l q) = exp (B j q) → l = i := by
    refine eventually_all.mpr fun l => ?_
    by_cases hl : l = i
    · exact Eventually.of_forall fun _ _ => hl
    have hn : exp (F l p) ≠ exp (B j p) :=
      fun e => hl (h₀.inj (e.trans ((hβ j).trans he.symm)))
    have hu := ((h₀.analytic l).cexp'.continuousAt.sub
      (hb.analytic j).cexp'.continuousAt).eventually_ne (sub_ne_zero.mpr hn)
    exact hu.mono fun _ hn e => False.elim (hn (sub_eq_zero.mpr e))
  have hwin : ∀ᶠ q in 𝓝 p, wins j (fun l => B l q) → exp (F i q) = exp (B j q) := by
    filter_upwards [h,hB,hsep] with q hq hq' hs hw
    obtain ⟨δ,hδ,hδ'⟩ := hq'.realize j ((wins_best hq'.best hw j).mpr rfl)
    obtain ⟨l,hl⟩ := hq.cover δ hδ
    have ee := hl.trans hδ'.symm
    exact (hs l ee) ▸ ee
  have hh := winner_identity (h₀.analytic i).cexp' (hb.analytic j).cexp' hA
    (chart_onto hk hr hb hd) (i := j) (fun l => (hv l).trans (hv j).symm) hwin
  intro v
  rw [fderiv_eq_of_exp (h₀.analytic i) (hb.analytic j) hh]
  exact hd j v

end HeunSpectralTrees.Transfer
