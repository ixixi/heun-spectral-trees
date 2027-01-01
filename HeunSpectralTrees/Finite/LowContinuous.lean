module

public import HeunSpectralTrees.Finite.LowFollow

@[expose] public section

/-! # Continuity of the reciprocal integrals through the changes of branch -/

namespace HeunSpectralTrees.Finite.Low

open Set LowRadial LowContact.Motion LowContact.Motion.Broken
open scoped Real

noncomputable section
variable {k : ℕ} {ℓ : Fin (k+1) → ℝ} {X : ℝ → Fin (k+1) → ℂ}
    {g : ℝ → Fin (k+1) → ℝ → ℂ} {A : ℝ → Fin (k+1) → Arm}
    {Q : ℝ → Fin (k+1) → ℂ} {C : ℂ}

theorem acts_cont (hk : 1 < k) (op : Operation k) :
    ContinuousPeriods (fun q => Acts k op (periods q)) := by
  rcases op with _|⟨b,i⟩
  · exact periods_continuous hk
  exact (periods_continuous hk).move b i

theorem axis_continuous (h : MovingAxes ℓ X g)
    (he : ∀ t ∈ unit, ∀ j, (A t j).curve = g t j) (hl : LiftAxes ℓ X g A)
    (hp : PathData X Q A C) (hs : SingleContact k) (hr : Returns k)
    (j : Fin (k+1)) : ContinuousOn (fun t => axisValue ℓ g t j) unit := by
  let P (u : ℝ) := ContinuousOn (fun t => axisValue ℓ g t j) (Icc 0 u)
  have hz : P 0 := by simp [P]
  refine finite_continuation hp.contacts P hz ?_ 1 (right_mem_Icc.mpr zero_le_one)
  intro u v hu huv hv hu' hd hi
  have hI : Icc u v ⊆ unit := Icc_subset_Icc hu hv
  have ha : Primary (A u) (Q u) C := by
    rcases hu' with rfl|hu'
    · exact hp.start_primary
    exact (hp.track hs hr _ hu'.1).2 hu'.2
  have hd' : Apart X u v :=
    fun t ht i j hij e => hd t ht ⟨hI (Ioo_subset_Icc_self ht),i,j,hij,e⟩
  obtain ⟨R,σ,op,hc,hf⟩ := hp.follow hs hI huv hd' ha
  unfold P at hi ⊢
  rw [← Icc_union_Icc_eq_Icc hu huv.le]
  refine hi.union_of_isClosed ?_ isClosed_Icc isClosed_Icc
  have hrot : ContinuousOn (fun t => commonRotation k (lengthScale ℓ t)) unit := by
    unfold commonRotation
    have := lengthScale_continuous h.order h.length
    fun_prop
  have hm := (acts_cont hp.index op j).comp hc.continuousOn
    (show MapsTo R (Icc u v) {q | Good q} from fun t ht => (hf t ht).1)
  refine ((((continuousOn_const (c := C)).mul ((scalar_cont k).comp hc).continuousOn).mul hm).div
    (hrot.mono hI) (fun t ht => h.factor_ne _ (hI ht))).congr ?_
  intro t ht
  obtain ⟨hg,hx,hm⟩ := hf t ht
  have hη := axes_eta h he hl (hI ht)
  have hv := matches_eta hp.index hl (hI ht) (fun i => (hη i).1) hg σ hx hm j
  exact (eq_div_iff (h.factor_ne t (hI ht))).mpr
    ((mul_comm _ _).trans ((hη j).2.symm.trans hv))

end
end HeunSpectralTrees.Finite.Low
