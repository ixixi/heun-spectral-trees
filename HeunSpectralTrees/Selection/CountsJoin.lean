module

public import HeunSpectralTrees.Selection.CountsVelocity

/-!
# Agreement across the join with the terminal line
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

open MeasureTheory HeunSpectralTrees.Periods
open scoped Real Classical

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ δ : ℝ → ℂ} {μ : ProbabilityMeasure ℂ}

variable {p : Marked k} {P G : Marked k × ℂ → ℂ} {A : Marked k → ℝ → ℂ}
    {s r ρ : ℝ}

theorem motion_join (hk : 0 < k) (h : MotionReady p γ s r)
    (ha : MotionRegular p γ s A) (he : MotionEnd p P G r ρ) :
    ∀ᶠ u : Marked k × ℝ in 𝓝 (p,s),
      outgoing G (motionConstant P A s) u.1 u.2 = A u.1 u.2 := by
  have ht : Tendsto (fun u : Marked k × ℝ ↦ A u.1 u.2) (𝓝 (p,s)) (𝓝 (γ s)) := by
    have hh := ha.regular.self_of_nhds.1.tendsto
    change Tendsto _ _ (𝓝 (A p s)) at hh
    rw [ha.base_near.eq_of_nhds] at hh
    exact hh
  filter_upwards [motion_constant hk h ha he,
    (ht.inv₀ h.1).eventually (isOpen_ball.mem_nhds h.2.1),
    (continuous_fst.tendsto (p,s)).eventually he.2.2.2.2] with u hc hb hu
  have hh := (hu.2.2.1 _ hb).2.2.1
  dsimp only at hh
  unfold outgoing
  rw [← hc,motionConstant,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr
    (Real.exp_pos _).ne'),hh,inv_inv]

def continued (s : ℝ) (A B : Marked k → ℝ → ℂ) (q : Marked k) (t : ℝ) : ℂ :=
  if t ≤ s then A q t else B q t

variable {B : Marked k → ℝ → ℂ}

theorem continued_early (hj : ∀ᶠ u : Marked k × ℝ in 𝓝 (p,s), B u.1 u.2 = A u.1 u.2)
    {x : ℝ} (hx : x ≤ s) :
    Function.uncurry (continued s A B) =ᶠ[𝓝 (p,x)] Function.uncurry A := by
  rcases hx.eq_or_lt with rfl|hx
  · filter_upwards [hj] with u hu
    simp only [Function.uncurry,continued,hu,ite_self]
  filter_upwards [(continuous_snd.tendsto (p,x)).eventually (gt_mem_nhds hx)] with u hu
  exact ite_eq_left (le_of_lt hu)

theorem continued_late (hj : ∀ᶠ u : Marked k × ℝ in 𝓝 (p,s), B u.1 u.2 = A u.1 u.2) :
    ∀ᶠ q in 𝓝 p, EqOn (continued s A B q) (B q) (Ici s) := by
  filter_upwards [((continuous_id.prodMk continuous_const).tendsto p).eventually hj]
    with q hq t ht
  simp only [continued]
  split
  next h => cases h.antisymm ht; exact hq.symm
  rfl

theorem continued_continuous (ha : MotionTo p γ s A)
    (hj : ∀ᶠ u : Marked k × ℝ in 𝓝 (p,s), B u.1 u.2 = A u.1 u.2)
    (hb : ∀ t ≥ s, ContinuousAt (Function.uncurry B) (p,t)) :
    ∀ t ∈ Ici (0:ℝ), ContinuousAt (Function.uncurry (continued s A B)) (p,t) := by
  intro t _
  rcases le_or_gt t s with ht|ht
  · exact (ha.point _ ht).congr (continued_early hj ht).symm
  apply (hb _ ht.le).congr
  filter_upwards [(continuous_snd.tendsto (p,t)).eventually (lt_mem_nhds ht)] with u hu
  exact (ite_eq_right (not_le.mpr hu)).symm

theorem continued_edge (ha : MotionTo p γ s A)
    (hj : ∀ᶠ u : Marked k × ℝ in 𝓝 (p,s), B u.1 u.2 = A u.1 u.2)
    (hb : ∀ᶠ q in 𝓝 p, ContinuousOn (B q) (Ici s)) :
    ∀ᶠ q in 𝓝 p, Continuous (continued s A B q) ∧ ∀ t ≤ 0, continued s A B q t = q.2 := by
  filter_upwards [ha.edge,continued_late hj,hb] with q hq hj' hb'
  constructor
  · have hx : ContinuousOn (continued s A B q) (Iic s) :=
      hq.1.congr (fun _ ht ↦ ite_eq_left ht)
    have hy := hb'.congr hj'
    have hh := hx.union_of_isClosed hy isClosed_Iic isClosed_Ici
    rwa [Set.Iic_union_Ici,continuousOn_univ] at hh
  intro t ht
  exact (ite_eq_left (ht.trans ha.positive.le)).trans (hq.2 _ ht)

end HeunSpectralTrees.Selection
