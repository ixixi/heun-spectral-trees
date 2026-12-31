module

public import HeunSpectralTrees.Main.MarkRatio
public import HeunSpectralTrees.Main.MarkSurvival

/-! # The marked periods above an action fibre -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Transfer
open Selection Geometry Energy Set Filter Topology Complex
open scoped Classical
variable {k : ℕ} {p q : Marked k} {F : {γ // RayAt p γ} → Marked k → ℂ}

def periodSet (p : Marked k) : Set ℂ :=
  {w | ∃ γ δ ε, RayAt p γ ∧ RayAt p δ ∧ RayAt p ε ∧
    LongTriple k p.2 γ δ ε ∧ periodRatio γ δ ε p.2 = w}

structure Branches (p : Marked k) (F : {γ // RayAt p γ} → Marked k → ℂ) : Prop where
  height : ∀ i, (F i p).re = metricHeight k (rootPolynomial p.1) p.2
  variation : ∀ i, FirstVariation p i.val (F i)
  near : ∀ᶠ q in 𝓝 p, Chart F q ∧
    ∃ θ : ℝ, ∀ i δ, RayAt q δ → exp (F i q) = terminalCoefficient δ →
      ∀ a : ℝ, Starts i.val p.2 a ↔ Starts δ q.2 (a+θ)

theorem branches (hk : 0 < k) (hr : RegularMark p) : ∃ F, Branches p F := by
  obtain ⟨F,_,h₀,hv,h⟩ := rotating_chart hk hr
  exact ⟨F,h₀,hv,h⟩

def actionArray (F : {γ // RayAt p γ} → Marked k → ℂ) (q : Marked k)
    (i : {γ // RayAt p γ}) := F i q

theorem Branches.function_at (h : Branches p F) (hk : 0 < k) (hr : RegularMark p) :
    ∀ᶠ q in 𝓝 p, Chart F q ∧
      (∀ i δ, RayAt q δ → exp (F i q) = terminalCoefficient δ →
        momentBranch (F i) q = rayMoment δ q.2) ∧
      ∃ θ : ℝ, ∀ i δ, RayAt q δ → exp (F i q) = terminalCoefficient δ →
        ∀ a : ℝ, Starts i.val p.2 a ↔ Starts δ q.2 (a+θ) := by
  have : Finite {γ // RayAt p γ} := (shortestRay_count hk (natDegree_rootPolynomial p.1)
    (monic_rootPolynomial _) hr.1 hr.2).2.1
  let := Fintype.ofFinite {γ // RayAt p γ}
  have hbase : ∀ᶠ q in 𝓝 p, Chart F q := h.near.mono fun _ hq => hq.1
  filter_upwards [h.near,hr.eventually,eventually_eventually_nhds.mpr hbase] with q hq hreg hh
  exact ⟨hq.1,fun i _ hδ he => (chart_variation hk hreg hh i hδ he).moment hk,hq.2⟩

theorem Branches.period_germ (h : Branches p F) (hk : 1 < k) (hr : RegularMark p)
    {w : ℂ} (hw : w ∈ periodSet p) :
    ∃ R : Marked k → ℂ, AnalyticAt ℂ R p ∧ R p = w ∧
      ∀ᶠ q in 𝓝 p, actionArray F q = actionArray F p →
        R q ∈ periodSet q ∧ metricHeight k (rootPolynomial q.1) q.2 =
          metricHeight k (rootPolynomial p.1) p.2 := by
  have hk' : 0 < k := by omega
  obtain ⟨γ,δ,ε,hγ,hδ,hε,hL,rfl⟩ := hw
  let i : {γ // RayAt p γ} := ⟨γ,hγ⟩
  let j : {γ // RayAt p γ} := ⟨δ,hδ⟩
  let l : {γ // RayAt p γ} := ⟨ε,hε⟩
  have ha := h.near.self_of_nhds.1.analytic
  refine ⟨ratioBranch (F i) (F j) (F l),
    analytic_ratio hk hr hγ hδ hL.distinct.1 (ha i) (ha j) (ha l)
      (h.variation i) (h.variation j),?_,?_⟩
  · rw [ratioBranch,(h.variation i).moment hk',(h.variation j).moment hk',
      (h.variation l).moment hk']
    rfl
  filter_upwards [h.function_at hk' hr] with q hq he
  obtain ⟨hc,hm,θ,hθ⟩ := hq
  have hh (m : {γ // RayAt p γ}) : (F m q).re = metricHeight k (rootPolynomial p.1) p.2 :=
    (congrArg Complex.re (congrFun he m)).trans (h.height m)
  have hv : metricHeight k (rootPolynomial q.1) q.2 = metricHeight k (rootPolynomial p.1) p.2 := by
    obtain ⟨m,hb⟩ := hc.best.1
    exact hb.symm.trans (hh m)
  have he' (m) := hc.realize m ((hh m).trans hv.symm)
  obtain ⟨u,hu,heu⟩ := he' i
  obtain ⟨v,hv',hev⟩ := he' j
  obtain ⟨z,hz,hez⟩ := he' l
  refine ⟨⟨u,v,z,hu,hv',hz,(LongTriple.rotate (hθ i u hu heu)
    (hθ j v hv' hev) (hθ l z hz hez)).mp hL,?_⟩,hv⟩
  rw [ratioBranch,hm i u hu heu,hm j v hv' hev,hm l z hz hez]
  rfl

end HeunSpectralTrees.Transfer
