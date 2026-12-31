module

public import HeunSpectralTrees.Selection.BarrierFibre
public import HeunSpectralTrees.Selection.BarrierClosure
public import HeunSpectralTrees.Selection.RankRestriction
public import HeunSpectralTrees.Geometry.Correspondence

/-!
# The local one-ray condition in action coordinates
-/

@[expose] public section

open Filter Topology Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

theorem strictWinner_iff {ι : Type*} {z : ι → ℂ} {m : ℝ}
    (h : IsGreatest (range fun i ↦ (z i).re) m) :
    strictWinner z ↔ ¬ ∃ i j, i ≠ j ∧ (z i).re = m ∧ (z j).re = m := by
  obtain ⟨⟨i,hi⟩,hm⟩ := h
  change (z i).re = m at hi
  have hb (j : ι) : (z j).re ≤ m := hm (mem_range_self j)
  constructor
  · rintro ⟨l,hl⟩ ⟨a,b,hab,ha,hb'⟩
    have he (j : ι) (hj : (z j).re = m) : j = l :=
      by_contradiction fun h ↦ ((hl j h).trans_le (hb l)).ne hj
    exact hab ((he a ha).trans (he b hb').symm)
  · intro hn
    refine ⟨i,?_⟩
    intro j hj
    rw [hi]
    exact (hb j).lt_of_ne fun h ↦ hn ⟨j,i,hj,h,hi⟩

variable {k : ℕ} {p : Marked k}

theorem variation_tie (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (ht : (rootPolynomial p.1).eval p.2 ≠ 0) :
    ∃ F : {γ // RayAt p γ} → Marked k → ℂ,
      (∀ γ, AnalyticAt ℂ (F γ) p) ∧
      (∀ γ, (F γ p).re = metricHeight k (rootPolynomial p.1) p.2) ∧
      (∀ γ, ∀ v : Marked k, fderiv ℂ (F γ) p v = (k:ℂ)⁻¹ *
        (v.2 * rayMoment γ.val p.2 - ∑ j, v.1 j * rayMoment γ.val (p.1 j))) ∧
      ∀ᶠ q in 𝓝 p, IsGreatest (range fun γ ↦ (F γ q).re)
        (metricHeight k (rootPolynomial q.1) q.2) ∧
        (¬ IsTie k (rootPolynomial q.1) q.2 ↔ strictWinner (fun γ ↦ F γ q)) := by
  have : Finite {γ // RayAt p γ} := (shortestRay_count hk (natDegree_rootPolynomial p.1)
    (monic_rootPolynomial p.1) hm ht).2.1
  obtain ⟨P,h₀,hp,h⟩ := selected_actions hk hm ht
  have hv := eventually_all.mpr fun γ : {γ // RayAt p γ} ↦
    action_variation γ.property hk hm ht h₀ hp
  obtain ⟨s,hs,hs',hs₀⟩ := (h.and (hv.and (eventually_gt_atTop 0))).exists
  choose F g hF using fun γ : {γ // RayAt p γ} ↦ hs γ.val γ.property
  have hA (γ) := (hF γ).1
  refine ⟨F,fun γ ↦ (hA γ).1,fun γ ↦ (hA γ).2.2.1.self_of_nhds γ.property,
    fun γ ↦ hs' γ _ (hA γ),?_⟩
  filter_upwards [action_envelope hk hm ht hA,selected_tie hk hm ht hs₀ hF] with q hq he
  exact ⟨hq,(not_congr he).trans (strictWinner_iff hq).symm⟩

variable {X : Fin (k+1) → ℂ}

theorem barrier_actions (hk : 2 ≤ k) (hx : divisorProduct X ≠ 0)
    [Fintype {γ // RayAt (X,(0:ℂ)) γ}] :
    ∃ A : (Fin (k+1) → ℂ) → {γ // RayAt (X,(0:ℂ)) γ} → ℂ,
      AnalyticAt ℂ A X ∧ Function.Surjective (fderiv ℂ A X) ∧
      (∀ i j, (A X i).re = (A X j).re) ∧
      (∀ᶠ Y in 𝓝 X, Y ∈ oneRayRoots k ↔ strictWinner (A Y)) ∧
      ∀ᶠ Y in 𝓝 X, A Y = A X → metricHeight k (rootPolynomial Y) 0 =
        metricHeight k (rootPolynomial X) 0 := by
  have hm := regular_multiplicity hk (divisor_ne_zero.mp hx).2
  have ht := divisor_nonroot hx
  obtain ⟨F,ha,h₀,hd,hmax⟩ := variation_tie (p := (X,0)) (by omega) hm ht
  let I := {γ // RayAt (X,(0:ℂ)) γ}
  let f := fun i : I ↦ onCentres id 0 (F i)
  have he : (X,(0:ℂ)).1 = X ∘ id := rfl
  have hc (i) : AnalyticAt ℂ (f i) X := (centres_chain he (ha i)).1
  have hs := centres_surjective (fun γ : I ↦ γ.property) Subtype.val_injective (by omega)
    hm ht Function.surjective_id he ha hd
  have hv := (show ContinuousAt (fun Y ↦ (Y,(0:ℂ))) X from
    continuousAt_id.prodMk_nhds continuousAt_const).eventually hmax
  refine ⟨fun Y i ↦ f i Y,AnalyticAt.pi hc,?_,fun i j ↦ (h₀ i).trans (h₀ j).symm,?_,?_⟩
  · rw [fderiv_pi (φ := f) (fun i ↦ (hc i).differentiableAt)]
    exact hs
  · filter_upwards [hv,(divisor_analytic X).continuousAt.eventually_ne hx] with Y hY hY'
    exact ⟨fun h ↦ hY.2.mp h.2,fun h ↦ ⟨hY',hY.2.mpr h⟩⟩
  · filter_upwards [hv] with Y hY hEq
    have hh := hY.1
    change IsGreatest (range fun i ↦ (f i Y).re) (metricHeight k (rootPolynomial Y) 0) at hh
    simp_rw [show ∀ i, f i Y = f i X from fun i ↦ congrFun hEq i] at hh
    exact hh.unique hv.self_of_nhds.1

end HeunSpectralTrees.Selection
