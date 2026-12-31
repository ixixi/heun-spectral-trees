module

public import HeunSpectralTrees.Geometry.Gap
public import HeunSpectralTrees.Geometry.SupportTree
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! # From ordered terminal angles and the jump law to a connected tree -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open MeasureTheory Set Filter
open scoped Function Topology

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Lift the first terminal angle by one turn upon closing the cycle.
When d = 1 the sole gap is measured around the entire circle. -/
def turnLift (d : ℕ) (θ : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j < d then θ j else θ 0 + 1

/-- Consecutive differences for the given cyclic ordering of incidences. -/
def turnGap (d : V → ℕ) (θ : V → ℕ → ℝ) (a : Σ v, Fin (d v)) : ℝ :=
  turnLift (d a.1) (θ a.1) (a.2.val + 1) - turnLift (d a.1) (θ a.1) a.2.val

omit [Fintype V] [DecidableEq V] in
theorem turnGap_singleton (d : V → ℕ) (θ : V → ℕ → ℝ) (a : Σ v, Fin (d v))
    (hd : d a.1 = 1) : turnGap d θ a = 1 := by
  have h : a.2.val = 0 := by have := a.2.isLt; omega
  simp [turnGap, turnLift, hd, h]

/-- Both occurrences of a loop are counted in the ordering, prior to
any simplicity conclusion. The angles are read in order from the chosen lift. -/
theorem winding_of_order (src dst : E → V) (b c : E → ℝ)
    (d : V → ℕ) (hd : ∀ v, 0 < d v)
    (order : (E ⊕ E) ≃ (Σ v, Fin (d v)))
    (hs : ∀ e, (order (.inl e)).1 = src e)
    (ht : ∀ e, (order (.inr e)).1 = dst e)
    (θ : V → ℕ → ℝ)
    (hb : ∀ e, b e = turnGap d θ (order (.inl e)))
    (hc : ∀ e, c e = turnGap d θ (order (.inr e))) (v : V) :
    winding src dst b c v = 1 := by
  let F := fun a : Σ w, Fin (d w) => if v = a.1 then turnGap d θ a else 0
  have claim (w : V) : (∑ j : Fin (d w), F ⟨w,j⟩) = if v = w then 1 else 0 := by
    by_cases he : v = w
    · simp only [F, he, ite_true, turnGap]
      rw [Fin.sum_univ_eq_sum_range (fun i =>
        turnLift (d w) (θ w) (i + 1) - turnLift (d w) (θ w) i)]
      exact cyclic_gap_sum _ _ (by simp [turnLift, hd w])
    · simp [F, he]
  calc
    _ = ∑ a : E ⊕ E, F (order a) := by
      rw [Fintype.sum_sum_type, winding, Finset.sum_add_distrib]
      simp only [F, hb, hc, hs, ht]
    _ = ∑ a, F a := Equiv.sum_comp order F
    _ = 1 := by
      rw [Fintype.sum_sigma]
      simp [claim]

/-- A coalescing pair gives two possible one-sided limits, zero and one.
The zero alternative is incompatible with the mass and the opposite endpoint
bound. This also works when the two endpoint vertices coincide. -/
theorem edge_gap_limits {b F : ℝ → ℝ} {m D p q : ℝ}
    (hD : ∀ x ∈ Ioo (0 : ℝ) 1, b x + F x = D)
    (hb : ∀ x ∈ Ioo (0 : ℝ) 1, b x ∈ Ioo (0 : ℝ) 1)
    (hf₀ : Tendsto F (𝓝[>] 0) (𝓝 0))
    (hf₁ : Tendsto F (𝓝[<] 1) (𝓝 m)) (hm : 0 < m)
    (hp : Tendsto b (𝓝[>] 0) (𝓝 p) ∨ Tendsto b (𝓝[>] 0) (𝓝 0))
    (hq : Tendsto (fun x => 1 - b x) (𝓝[<] 1) (𝓝 q) ∨
      Tendsto (fun x => 1 - b x) (𝓝[<] 1) (𝓝 0)) :
    0 < p ∧ 0 < q ∧ p + q = 1 + m := by
  obtain ⟨r,s,hr,hs,_,_,hrs⟩ := oriented_gap_limits hD hb hf₀ hf₁
  have hr₁ : r ≤ 1 := by
    apply le_of_tendsto hr
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
    exact (hb x hx).2.le
  have hs₁ : s ≤ 1 := by
    apply le_of_tendsto hs
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with x hx
    exact sub_le_self _ (hb x hx).1.le
  have hr₀ : 0 < r := by linarith
  have hs₀ : 0 < s := by linarith
  have hep := hp.resolve_right fun h => hr₀.ne' (tendsto_nhds_unique hr h)
  have heq := hq.resolve_right fun h => hs₀.ne' (tendsto_nhds_unique hs h)
  rw [tendsto_nhds_unique hep hr, tendsto_nhds_unique heq hs]
  exact ⟨hr₀, hs₀, hrs⟩

/-- A flux law in each oriented parameter, together with the actual limiting
terminal angles, gives the endpoint identities used in the counting proof.
No endpoint signs, mass identities or connectedness hypotheses occur as input. -/
theorem support_tree_of_angles
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [HereditarilyLindelofSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (src dst : E → V) (p : V → X) (arc : E → Set X)
    (hcov : μ.support = range p ∪ ⋃ e, arc e)
    (ho : ∀ e, ∃ U, IsOpen U ∧ arc e = U ∩ μ.support)
    (hdj : Pairwise (Disjoint on arc))
    (hpre : ∀ e, IsPreconnected (arc e))
    (hp : ∀ e, p (src e) ∈ closure (arc e))
    (hp' : ∀ e, p (dst e) ∈ closure (arc e))
    (d : V → ℕ) (hd : ∀ v, 0 < d v)
    (order : (E ⊕ E) ≃ (Σ v, Fin (d v)))
    (hs : ∀ e, (order (.inl e)).1 = src e)
    (ht : ∀ e, (order (.inr e)).1 = dst e)
    (θ : V → ℕ → ℝ)
    (b A F f : E → ℝ → ℝ) (n : E → ℤ)
    (hb : ∀ e x, x ∈ Ioo (0 : ℝ) 1 → b e x ∈ Ioo (0 : ℝ) 1)
    (ha : ∀ e x, x ∈ Ioo (0 : ℝ) 1 → b e x = (n e : ℝ) - A e x)
    (ha' : ∀ e x, x ∈ Ioo (0 : ℝ) 1 → HasDerivAt (A e) (f e x) x)
    (hf' : ∀ e x, x ∈ Ioo (0 : ℝ) 1 → HasDerivAt (F e) (f e x) x)
    (hf₀ : ∀ e, Tendsto (F e) (𝓝[>] 0) (𝓝 0))
    (hf₁ : ∀ e, Tendsto (F e) (𝓝[<] 1) (𝓝 (μ.real (arc e))))
    (hb₀ : ∀ e, Tendsto (b e) (𝓝[>] 0) (𝓝 (turnGap d θ (order (.inl e)))) ∨
      Tendsto (b e) (𝓝[>] 0) (𝓝 0))
    (hb₁ : ∀ e, Tendsto (fun x => 1 - b e x) (𝓝[<] 1) (𝓝 (turnGap d θ (order (.inr e)))) ∨
      Tendsto (fun x => 1 - b e x) (𝓝[<] 1) (𝓝 0)) :
    IsConnected μ.support ∧ (incidenceGraph src dst).IsTree ∧
      (∀ e, src e ≠ dst e) ∧ Function.Injective fun e => s(src e, dst e) := by
  let v := fun e => turnGap d θ (order (.inl e))
  let w := fun e => turnGap d θ (order (.inr e))
  have hedge (e : E) : 0 ≤ v e ∧ 0 ≤ w e ∧ v e + w e = 1 + μ.real (arc e) := by
    obtain ⟨D,hD⟩ := gap_add_mass_const (ha e) (ha' e) (hf' e)
    have hm : 0 < μ.real (arc e) := by
      apply relative_mass_pos _ (ho e)
      by_contra hempty
      have := hp e
      simp [Set.not_nonempty_iff_eq_empty.mp hempty] at this
    obtain ⟨hv, hw, hsum⟩ := edge_gap_limits hD (hb e) (hf₀ e) (hf₁ e) hm (hb₀ e) (hb₁ e)
    exact ⟨hv.le, hw.le, hsum⟩
  exact support_tree_of_winding μ src dst p arc hcov ho hdj hpre hp hp' v w
    (fun e => (hedge e).1) (fun e => (hedge e).2.1) (fun e => (hedge e).2.2)
    (winding_of_order src dst v w d hd order hs ht θ (fun _ => rfl) (fun _ => rfl))

end HeunSpectralTrees.Geometry
