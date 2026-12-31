module

public import HeunSpectralTrees.Main.MarkFibre

/-! # Closed graph of the marked ratios away from the divisor -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Transfer
open Selection Geometry Energy Set Filter Topology Complex
open scoped Classical
variable {k : ℕ} {p : Marked k} {F : {γ // RayAt p γ} → Marked k → ℂ}

theorem Branches.upper (h : Branches p F) (hk : 0 < k) (hr : RegularMark p) :
    ∀ᶠ q in 𝓝 p, ∀ v ∈ periodSet q,
      ∃ i j l : {γ // RayAt p γ}, LongTriple k p.2 i.val j.val l.val ∧ ratioBranch (F i) (F j) (F l) q = v := by
  filter_upwards [h.function_at hk hr] with q hh v hv
  obtain ⟨hc,hm,θ,hθ⟩ := hh
  obtain ⟨γ,δ,ε,hγ,hδ,hε,hL,rfl⟩ := hv
  obtain ⟨i,hi⟩ := hc.cover _ hγ
  obtain ⟨j,hj⟩ := hc.cover _ hδ
  obtain ⟨l,hl⟩ := hc.cover _ hε
  refine ⟨i,j,l,(LongTriple.rotate (hθ i _ hγ hi) (hθ j _ hδ hj) (hθ l _ hε hl)).mpr hL,?_⟩
  rw [ratioBranch,hm i _ hγ hi,hm j _ hδ hj,hm l _ hε hl]
  rfl

theorem period_closed (hk : 1 < k) (hr : RegularMark p) {w : ℂ} (hw : w ∉ periodSet p) :
    ∀ᶠ q in 𝓝 (p,w), q.2 ∉ periodSet q.1 := by
  have hk' : 0 < k := by omega
  let I := {γ // RayAt p γ}
  have : Finite I := (shortestRay_count hk' (natDegree_rootPolynomial p.1)
    (monic_rootPolynomial _) hr.1 hr.2).2.1
  obtain ⟨F,h⟩ := branches hk' hr
  have ha := h.near.self_of_nhds.1.analytic
  have he : ∀ᶠ q in 𝓝 (p,w), ∀ i j l : I, LongTriple k p.2 i.val j.val l.val →
      ratioBranch (F i) (F j) (F l) q.1 ≠ q.2 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun l => ?_
    by_cases hL : LongTriple k p.2 i.val j.val l.val
    · have hR := analytic_ratio hk hr i.property j.property hL.distinct.1 (ha i)
        (ha j) (ha l) (h.variation i) (h.variation j)
      have hn : ratioBranch (F i) (F j) (F l) p ≠ w := by
        intro hw'
        rw [ratioBranch,(h.variation i).moment hk',(h.variation j).moment hk',
          (h.variation l).moment hk'] at hw'
        exact hw ⟨_,_,_,i.property,j.property,l.property,hL,hw'⟩
      have hv := (hR.continuousAt.tendsto.comp (continuous_fst.tendsto (p,w))).sub
        (continuous_snd.tendsto (p,w))
      exact (hv.eventually_ne (sub_ne_zero.mpr hn)).mono fun _ hy _ => sub_ne_zero.mp hy
    · exact Eventually.of_forall fun _ hv => False.elim (hL hv)
  filter_upwards [he,(continuous_fst.tendsto (p,w)).eventually (h.upper hk' hr)] with q hh hq hv
  obtain ⟨i,j,l,hL,heq⟩ := hq q.2 hv
  exact hh i j l hL heq

theorem periodSet_bound (hk : 1 < k) :
    ∃ B : ℝ, 0 < B ∧ ∀ {p : Marked k}, RegularMark p → ∀ w ∈ periodSet p, ‖w‖ ≤ B := by
  obtain ⟨B,hB,h⟩ := periodRatio_bound hk
  refine ⟨B,hB,?_⟩
  rintro q hq _ ⟨γ,δ,ε,hγ,hδ,hε,⟨_,_,_,ha,hb,hc,h₁,h₂,h₃,h₄⟩,rfl⟩
  exact h hγ hδ hε (natDegree_rootPolynomial _) (monic_rootPolynomial _) hq.1 hq.2
    ha hb hc h₁ h₂ h₃ h₄

end HeunSpectralTrees.Transfer
