module

public import HeunSpectralTrees.Main.MarkChart
public import HeunSpectralTrees.Selection.RankProjective

/-! # Varying every marked branch independently -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Transfer
open Selection Geometry Set Filter Topology Complex
open scoped Classical
variable {k : ℕ} {p : Marked k}

theorem chart_onto (hk : 0 < k) (hr : RegularMark p)
    [Fintype {γ // RayAt p γ}] {F : {γ // RayAt p γ} → Marked k → ℂ}
    (h : Chart F p) (hd : ∀ i, FirstVariation p i.val (F i)) :
    Function.Surjective (fderiv ℂ (fun q i => F i q) p) := by
  have he : p.1 = p.1 ∘ id := rfl
  have hs := centres_surjective (fun i : {γ // RayAt p γ} => i.property)
    Subtype.val_injective hk hr.1 hr.2 Function.surjective_id he h.analytic hd
  rw [fderiv_pi (φ := F) (fun i => (h.analytic i).differentiableAt)]
  intro y
  obtain ⟨v,hv⟩ := hs y
  refine ⟨(v,0),?_⟩
  ext1 i
  have hh : fderiv ℂ (onCentres id p.2 (F i)) p.1 v = y i := congrFun hv i
  rw [(centres_chain he (h.analytic i)).2] at hh
  exact hh

end HeunSpectralTrees.Transfer
