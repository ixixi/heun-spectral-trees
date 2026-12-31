module

public import HeunSpectralTrees.Main.MarkReduction
public import HeunSpectralTrees.Main.MarkNumber

/-! # The precise full-tie input needed for the transfer argument -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Transfer
open Selection Geometry Energy Set Filter Topology Complex
open scoped Real
variable {k : ℕ} {p : Marked k} {γ δ ε : ℝ → ℂ}

/-- It suffices to test full ties with distinct nonzero roots and mark zero. -/
def FullOrientation (k : ℕ) : Prop :=
  ∀ X : Fin (k+1) → ℂ, divisorProduct X ≠ 0 →
    Nat.card {γ // RayAt (X,(0:ℂ)) γ} = k+1 →
    ∀ Γ : Fin (k+1) → ℝ → ℂ, (∀ i, RayAt (X,(0:ℂ)) (Γ i)) →
    (∃ a, ∀ i, Starts (Γ i) 0 (a + i.val*stepAngle k)) →
      ∀ i j l : Fin (k+1), i ≠ j → (j-i).val < (l-i).val →
        signedArea (rayMoment (Γ i) 0) (rayMoment (Γ j) 0) (rayMoment (Γ l) 0) < 0

theorem FullOrientation.strict (hk : 2 ≤ k) (hf : FullOrientation k) : StrictFullRatios k := by
  rintro X hx hn _ ⟨γ,δ,ε,hγ,hδ,hε,hL,rfl⟩
  have hk' : 0 < k := by omega
  have hr := regular_simple hk hx
  have hd := natDegree_rootPolynomial X
  have hQ := monic_rootPolynomial X
  have hne := distinct_rayMoment hγ hδ hk hd hQ hr.1 hr.2 hL.distinct.1
  apply (orientation_iff_ratio_im_neg hne.symm _).mp
  obtain ⟨a,b,d,ha,hb,hc,hab,hbd,hda,_⟩ := hL
  obtain ⟨Γ,hΓ,hg⟩ := full_numbering hk' hr hn hγ ha
  obtain ⟨j,hj,he⟩ := gap_number hk' hr hγ hδ ha hb ⟨by linarith,by linarith⟩
  obtain ⟨l,_,he'⟩ := gap_number hk' hr hγ hε ha hc ⟨by linarith,by linarith⟩
  have hjl : (j.val:ℝ) < l.val :=
    (mul_lt_mul_iff_left₀ (stepAngle_pos k)).mp (by linarith)
  have h := hf X hx hn Γ hΓ ⟨a,hg⟩ 0 j l hj.symm (by
    rw [sub_zero,sub_zero]
    exact_mod_cast hjl)
  have h₀ : Γ 0 = γ := (hΓ 0).eq_of_direction hγ hk' hd hQ hr.1 hr.2
    (show Starts (Γ 0) 0 a by simpa using hg 0) ha
  have h₁ : Γ j = δ := (hΓ j).eq_of_direction hδ hk' hd hQ hr.1 hr.2 (hg j)
    (show Starts δ 0 _ from he ▸ hb)
  have h₂ : Γ l = ε := (hΓ l).eq_of_direction hε hk' hd hQ hr.1 hr.2 (hg l)
    (show Starts ε 0 _ from he' ▸ hc)
  rwa [h₀,h₁,h₂] at h

theorem long_area (hk : 2 ≤ k) (hf : FullOrientation k)
    (hr : RegularMark p) (hγ : RayAt p γ) (hδ : RayAt p δ) (hε : RayAt p ε)
    (hL : LongTriple k p.2 γ δ ε) :
    signedArea (rayMoment γ p.2) (rayMoment δ p.2) (rayMoment ε p.2) < 0 := by
  have hne := distinct_rayMoment hγ hδ hk (natDegree_rootPolynomial _)
    (monic_rootPolynomial _) hr.1 hr.2 hL.distinct.1
  exact (orientation_iff_ratio_im_neg hne.symm _).mpr
    (ratio_transfer hk (hf.strict hk) hr (w := periodRatio γ δ ε p.2) ⟨_,_,_,hγ,hδ,hε,hL,rfl⟩)

end HeunSpectralTrees.Transfer
