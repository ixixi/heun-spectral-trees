module

public import HeunSpectralTrees.Main.MarkPeak
public import HeunSpectralTrees.Main.MarkPath

/-! # Separating colliding roots along a single analytic arc of the fibre -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Transfer
open Selection Geometry Set Filter Topology Complex
open scoped Classical
variable {k : ℕ} {X : Fin (k+1) → ℂ}
    {F : {γ // RayAt (X,(0:ℂ)) γ} → Marked k → ℂ}

theorem split_tangent (hk : 0 < k) (hr : RegularMark (X,(0:ℂ)))
    [Fintype {γ // RayAt (X,(0:ℂ)) γ}] (h : Branches (X,0) F) :
    ∃ u : Fin (k+1) → ℂ, (∀ i j, i ≠ j → X i = X j → u i ≠ u j) ∧
      ∀ i, fderiv ℂ (F i) (X,0) (u,0) = 0 := by
  let e : Fin (k+1) → Set.range X := fun i => ⟨X i,mem_range_self i⟩
  have he : Function.Surjective e := by
    rintro ⟨_,i,rfl⟩
    exact ⟨i,rfl⟩
  let Z : Set.range X → ℂ := Subtype.val
  let := (Set.finite_range X).fintype
  have hX : (X,(0:ℂ)).1 = Z ∘ e := rfl
  have ha := h.near.self_of_nhds.1.analytic
  have hs := centres_surjective (fun i : {γ // RayAt (X,(0:ℂ)) γ} => i.property)
    Subtype.val_injective hk hr.1 hr.2 he hX ha h.variation
  let d : Fin (k+1) → ℂ := fun i => (i.val:ℂ)
  obtain ⟨v,hv⟩ := hs (fun i => fderiv ℂ (F i) (X,0) (d,0))
  refine ⟨d - v ∘ e,?_,?_⟩
  · intro i j hij heq
    have he' : e i = e j := Subtype.ext heq
    simp only [Pi.sub_apply,Function.comp_apply,he',ne_eq,sub_left_inj,d,Nat.cast_inj]
    exact fun hh => hij (Fin.ext hh)
  · intro i
    have hh : fderiv ℂ (onCentres e 0 (F i)) Z v = fderiv ℂ (F i) (X,0) (d,0) :=
      congrFun hv i
    rw [(centres_chain hX (ha i)).2] at hh
    rw [show (d - v ∘ e,(0:ℂ)) = (d,0) - (v ∘ e,0) by simp,map_sub,hh,sub_self]

theorem split_path (hk : 0 < k) (hr : RegularMark (X,(0:ℂ)))
    [Fintype {γ // RayAt (X,(0:ℂ)) γ}] (h : Branches (X,0) F) :
    ∃ f : ℂ → Fin (k+1) → ℂ, f 0 = X ∧ AnalyticAt ℂ f 0 ∧
      (∀ᶠ z in 𝓝 0, actionArray F (f z,0) = actionArray F (X,0)) ∧
      ∀ᶠ z in 𝓝[≠] 0, divisorProduct (f z) ≠ 0 := by
  have he : (X,(0:ℂ)).1 = X ∘ id := rfl
  let a := fun i => onCentres id 0 (F i)
  let A := fun Y i => a i Y
  have ha := h.near.self_of_nhds.1.analytic
  have hc (i) : AnalyticAt ℂ (a i) X := (centres_chain he (ha i)).1
  have hs := centres_surjective (fun i : {γ // RayAt (X,(0:ℂ)) γ} => i.property)
    Subtype.val_injective hk hr.1 hr.2 Function.surjective_id he ha h.variation
  have hA : AnalyticAt ℂ A X := AnalyticAt.pi hc
  have he' := fderiv_pi (φ := a) (fun i => (hc i).differentiableAt)
  have hS : Function.Surjective (fderiv ℂ A X) := by
    unfold A
    rw [he']
    exact hs
  obtain ⟨u,hu,hd⟩ := split_tangent hk hr h
  have hv : fderiv ℂ A X u = 0 := by
    unfold A
    rw [he']
    ext1 i
    exact ((centres_chain he (ha i)).2 u).trans (hd i)
  obtain ⟨f,h₀,hf,hd',hh⟩ := fibre_path hA hS hv
  refine ⟨f,h₀,hf,hh,?_⟩
  have hi := path_separates hd' (by rw [h₀];exact hu)
  have hn : (rootPolynomial (f 0)).eval 0 ≠ 0 := by rw [h₀];exact hr.2
  have hg := (continuous_eval_labels k).continuousAt.comp'
    (f := fun z => (f z,(0:ℂ))) (hf.continuousAt.prodMk_nhds continuousAt_const)
  filter_upwards [hi,(hg.eventually_ne hn).filter_mono nhdsWithin_le_nhds] with z hz hez
  change (rootPolynomial (f z)).eval 0 ≠ 0 at hez
  rw [eval_rootPolynomial,Finset.prod_ne_zero_iff] at hez
  exact divisor_ne_zero.mpr ⟨fun j => (sub_ne_zero.mp (hez j (Finset.mem_univ _))).symm,hz⟩

end HeunSpectralTrees.Transfer
