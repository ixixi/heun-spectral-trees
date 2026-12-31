module

public import HeunSpectralTrees.Main.MarkGraph
public import HeunSpectralTrees.Main.MarkScale

/-! # A compact set of marked configurations and the objective on it -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Transfer
open Selection Geometry Energy Set Filter Topology Complex Metric
variable {k : ℕ} {X : Fin (k+1) → ℂ} {w : ℂ}

def failedMarks (k : ℕ) : Set ((Fin (k+1) → ℂ) × ℂ) :=
  {q | 0 ≤ q.2.im ∧ (divisorProduct q.1 ≠ 0 → q.2 ∈ periodSet (q.1,0))}

def badMark (X : Fin (k+1) → ℂ) (w : ℂ) : Prop :=
  divisorProduct X ≠ 0 ∧ w ∈ periodSet (X,0) ∧ 0 ≤ w.im

def cost (N : ℝ) (X : Fin (k+1) → ℂ) (w : ℂ) : ℝ :=
  barrierValue X * Real.exp (N*w.im)

theorem regular_simple (hk : 2 ≤ k) (hx : divisorProduct X ≠ 0) : RegularMark (X,(0:ℂ)) :=
  ⟨regular_multiplicity hk (divisor_ne_zero.mp hx).2,divisor_nonroot hx⟩

theorem closed_failedMarks (hk : 2 ≤ k) : IsClosed (failedMarks k) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨X,w⟩ h
  change ¬ (0 ≤ w.im ∧ (divisorProduct X ≠ 0 → w ∈ periodSet (X,0))) at h
  by_cases hw : 0 ≤ w.im
  · have hx : divisorProduct X ≠ 0 := fun he => h ⟨hw,fun hn => False.elim (hn he)⟩
    have ht : w ∉ periodSet (X,0) := fun hh => h ⟨hw,fun _ => hh⟩
    have hc : Continuous (fun q : (Fin (k+1) → ℂ) × ℂ => ((q.1,(0:ℂ)),q.2)) := by fun_prop
    have hp := (hc.tendsto (X,w)).eventually (period_closed hk (regular_simple hk hx) ht)
    have hd := (continuous_fst.tendsto (X,w)).eventually ((divisor_analytic X).continuousAt.eventually_ne hx)
    filter_upwards [hp,hd] with q hq hh
    exact fun ha => hq (ha.2 hh)
  · have hc : Continuous (fun q : (Fin (k+1) → ℂ) × ℂ => q.2.im) := by fun_prop
    filter_upwards [(hc.tendsto (X,w)).eventually (gt_mem_nhds (not_le.mp hw))] with q hq
    exact fun hh => hq.not_ge hh.1

theorem scaled_mark (hk : 2 ≤ k) (hx : badMark X w) :
    ∃ Y : Fin (k+1) → ℂ, Y ∈ sphere (0 : Fin (k+1) → ℂ) 1 ∧
      badMark Y w ∧ barrierValue Y = barrierValue X := by
  have hn : ‖X‖ ≠ 0 := norm_ne_zero_iff.mpr fun e =>
    (divisor_ne_zero.mp hx.1).1 0 (congrFun e 0)
  have hb : (‖X‖:ℂ)⁻¹ ≠ 0 := inv_ne_zero (ofReal_ne_zero.mpr hn)
  refine ⟨_,?_,⟨?_,scale_periods hk hx.1 hb hx.2.1,hx.2.2⟩,barrier_scaling hk hb X⟩
  · rw [mem_sphere,dist_zero_right,norm_smul,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hn]
  · rw [divisor_homogeneous]
    exact mul_ne_zero (pow_ne_zero _ hb) hx.1

theorem cost_maximum (hk : 2 ≤ k) (hx : badMark X w) (N : ℝ) :
    ∃ Y : Fin (k+1) → ℂ, ∃ r : ℂ, badMark Y r ∧
      ∀ Z : Fin (k+1) → ℂ, ∀ z : ℂ, badMark Z z → cost N Z z ≤ cost N Y r := by
  obtain ⟨B,_,hB⟩ := periodSet_bound hk
  let D := (sphere (0 : Fin (k+1) → ℂ) 1 ×ˢ closedBall (0:ℂ) B) ∩ failedMarks k
  have hc : IsCompact D := ((isCompact_sphere _ _).prod
    (isCompact_closedBall _ _)).inter_right (closed_failedMarks hk)
  have ha (Z : Fin (k+1) → ℂ) (z : ℂ) (hz : badMark Z z) :
      ∃ q ∈ D, cost N Z z = cost N q.1 q.2 := by
    obtain ⟨Y,hY,hb,he⟩ := scaled_mark hk hz
    refine ⟨(Y,z),⟨⟨hY,?_⟩,hb.2.2,fun _ => hb.2.1⟩,?_⟩
    · rw [mem_closedBall,dist_zero_right]
      exact hB (regular_simple hk hz.1) _ hz.2.1
    · exact congrArg (· * Real.exp (N*z.im)) he.symm
  have hv : ContinuousOn (fun q : (Fin (k+1) → ℂ) × ℂ => cost N q.1 q.2) D :=
    ((barrier_continuous hk).comp continuous_fst.continuousOn
      (show MapsTo Prod.fst D (sphere 0 1) from fun _ h => h.1.1)).mul (by fun_prop)
  obtain ⟨x,hx',he⟩ := ha X w hx
  obtain ⟨q,hq,hm⟩ := hc.exists_isMaxOn ⟨x,hx'⟩ hv
  have hp : 0 < cost N q.1 q.2 :=
    ((show 0 < cost N X w from mul_pos (barrier_positive.mpr hx.1)
      (Real.exp_pos _)).trans_eq he).trans_le (hm hx')
  have hn : divisorProduct q.1 ≠ 0 := by
    intro h
    rw [cost,barrier_zero h,zero_mul] at hp
    exact lt_irrefl _ hp
  refine ⟨q.1,q.2,⟨hn,hq.2.2 hn,hq.2.1⟩,?_⟩
  intro Z z hz
  obtain ⟨r,hr,h⟩ := ha Z z hz
  exact h.trans_le (hm hr)

end HeunSpectralTrees.Transfer
