module

public import HeunSpectralTrees.Selection.BarrierActions
public import HeunSpectralTrees.Geometry.ActionGerm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # A simultaneous chart for the height and the marked ends -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Transfer
open Selection Geometry Set Filter Topology Complex
open scoped Classical
variable {k : ℕ} {p : Marked k} {ι : Type*} {F : ι → Marked k → ℂ}

def RegularMark (p : Marked k) : Prop :=
  (∀ z, (rootPolynomial p.1).rootMultiplicity z < k) ∧ (rootPolynomial p.1).eval p.2 ≠ 0

structure Chart (F : ι → Marked k → ℂ) (q : Marked k) : Prop where
  analytic : ∀ i, AnalyticAt ℂ (F i) q
  inj : Function.Injective (fun i => exp (F i q))
  cover : ∀ δ, RayAt q δ → ∃ i, exp (F i q) = terminalCoefficient δ
  best : IsGreatest (range (fun i => (F i q).re)) (metricHeight k (rootPolynomial q.1) q.2)
  realize : ∀ i, (F i q).re = metricHeight k (rootPolynomial q.1) q.2 →
    ∃ δ, RayAt q δ ∧ exp (F i q) = terminalCoefficient δ

def FirstVariation (p : Marked k) (γ : ℝ → ℂ) (f : Marked k → ℂ) : Prop :=
  ∀ v : Marked k, fderiv ℂ f p v = (k:ℂ)⁻¹ *
    (v.2 * rayMoment γ p.2 - ∑ j, v.1 j * rayMoment γ (p.1 j))

theorem chart_of_selected (hk : 0 < k) (hr : RegularMark p)
    {P : Marked k × ℂ → ℂ} {s : ℝ} (hs : 0 < s)
    {F g : {γ // RayAt p γ} → Marked k → ℂ}
    (h : ∀ i, SelectedAction p i.val P s (F i) (g i)) :
    ∀ᶠ q in 𝓝 p, Chart F q := by
  have : Finite {γ // RayAt p γ} := (shortestRay_count hk (natDegree_rootPolynomial p.1)
    (monic_rootPolynomial _) hr.1 hr.2).2.1
  have h0 (i) := (h i).2.2.2.2.2.2
  have ht (i) : exp (F i p) = terminalCoefficient i.val :=
    (h0 i).self_of_nhds _ i.property (h i).2.2.1.symm
  have hi : Function.Injective (fun i => exp (F i p)) := by
    intro i j hij
    have he := (ht i).symm.trans (hij.trans (ht j))
    exact Subtype.ext (i.property.eq_of_terminal j.property hk (natDegree_rootPolynomial p.1)
      (monic_rootPolynomial _) hr.1 (congrArg unitDirection he))
  have hinj : ∀ᶠ q in 𝓝 p, Function.Injective (fun i => exp (F i q)) := by
    unfold Function.Injective
    simp only [eventually_all]
    intro i j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    have hh := ((h i).1.1.cexp'.continuousAt.sub (h j).1.1.cexp'.continuousAt).eventually_ne
      (sub_ne_zero.mpr (hi.ne hij))
    exact hh.mono fun _ hn he => False.elim (hn (sub_eq_zero.mpr he))
  filter_upwards [eventually_all.mpr fun i => (h i).1.1.eventually_analyticAt,
    hinj,eventually_all.mpr h0,selected_correspondence hk hr.1 hr.2 hs h,
    action_envelope hk hr.1 hr.2 (fun i => (h i).1)] with q ha hinj' he hc hmax
  refine ⟨ha,hinj',?_,hmax,?_⟩
  · intro δ hδ
    obtain ⟨i,hi,_⟩ := hc.2.1 δ hδ
    exact ⟨i,he i δ hδ hi⟩
  · intro i hi
    obtain ⟨δ,⟨hδ,hg⟩,_⟩ := (hc.2.2 i).mp hi
    exact ⟨δ,hδ,he i δ hδ hg⟩

theorem local_chart (hk : 0 < k) (hr : RegularMark p) :
    ∃ F : {γ // RayAt p γ} → Marked k → ℂ,
      (∀ᶠ q in 𝓝 p, Chart F q) ∧
      (∀ i, exp (F i p) = terminalCoefficient i.val) ∧
      (∀ i, (F i p).re = metricHeight k (rootPolynomial p.1) p.2) ∧
      (∀ i, FirstVariation p i.val (F i)) := by
  have : Finite {γ // RayAt p γ} := (shortestRay_count hk (natDegree_rootPolynomial p.1)
    (monic_rootPolynomial _) hr.1 hr.2).2.1
  obtain ⟨P,h₀,hp,h⟩ := selected_actions hk hr.1 hr.2
  have hv := eventually_all.mpr fun i : {γ // RayAt p γ} =>
    action_variation i.property hk hr.1 hr.2 h₀ hp
  obtain ⟨s,hs,hs',hs₀⟩ := (h.and (hv.and (eventually_gt_atTop 0))).exists
  choose F g hF using fun i : {γ // RayAt p γ} => hs i.val i.property
  exact ⟨F,chart_of_selected hk hr hs₀ hF,
    fun i => (hF i).2.2.2.2.2.2.self_of_nhds _ i.property (hF i).2.2.1.symm,
    fun i => (hF i).1.2.2.1.self_of_nhds i.property,fun i => hs' i _ (hF i).1⟩

end HeunSpectralTrees.Transfer
