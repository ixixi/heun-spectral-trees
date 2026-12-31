module

public import HeunSpectralTrees.Main.RayAnnulus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # An exhaustion avoiding the marked point and all roots with multiplicity -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Geometry Set Filter Topology Metric

variable {k : ℕ} {Q : ℂ[X]} {t z : ℂ} {ξ : Fin (k+1) → ℂ}
variable {ι : Type*} [Fintype ι] {Γ : ι → ℝ → ℂ} {c : ι → ℂ}

theorem energyCut.prod {α : Type*} [DecidableEq α] {F M : ℂ → ℂ} {u : α → ℕ → ℂ → ℂ}
    (hu : ∀ i, energyCut F M (u i)) (s : Finset α) :
    energyCut F M (fun n z => ∏ i ∈ s, u i n z) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    refine ⟨fun _ => contDiff_const,fun _ _ => ⟨1,⟨one_pos.le,le_rfl⟩,by simp⟩,?_⟩
    intro A _
    simp [vanishes,holTest]
  | @insert i s h ih =>
    simp only [Finset.prod_insert h]
    exact (hu i).mul ih

def outer (n : ℕ) : ℝ := (n:ℝ) + 1

def innerRadius (n : ℕ) : ℝ := (outer n)⁻¹

theorem outer_pos (n : ℕ) : 0 < outer n := by unfold outer; positivity

theorem inner_pos (n : ℕ) : 0 < innerRadius n := inv_pos.mpr (outer_pos n)

theorem outer_limit : Tendsto outer atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

theorem inner_limit : Tendsto innerRadius atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp outer_limit

def exhaust (ξ : Fin (k+1) → ℂ) (t : ℂ) (n : ℕ) (w : ℂ) :=
  radial t (outer n) w * ((1 - radial t (innerRadius n) w) *
    ∏ j, (1 - radial (ξ j) (innerRadius n) w))

theorem exhaust_compact (ξ : Fin (k+1) → ℂ) (t : ℂ) (n : ℕ) :
    HasCompactSupport (exhaust ξ t n) := (radial_compact t (outer_pos n)).mul_right

theorem exhaust_regular (hQ : Q.Monic) (hξ : Q.roots = ↑(List.ofFn ξ)) (n : ℕ)
    (hz : z ∈ tsupport (exhaust ξ t n)) : z ≠ t ∧ Q.eval z ≠ 0 := by
  have h : ∀ x, x ∈ ({t} ∪ range ξ) → z ≠ x := by
    intro x hx he
    subst z
    have h₁ : ∀ᶠ w in 𝓝 x, exhaust ξ t n w = 0 := by
      filter_upwards [ball_mem_nhds x (half_pos (inner_pos n))] with w hw
      have h₂ := radial_one (inner_pos n) (mem_ball_iff_norm.mp hw).le
      rcases hx with (hx | ⟨i,rfl⟩)
      · have hxt : x = t := hx
        simp [exhaust,hxt ▸ h₂]
      · have hm : ∏ j, (1 - radial (ξ j) (innerRadius n) w) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h₂,sub_self])
        simp only [exhaust,hm,mul_zero]
    exact (mem_closure_iff_frequently.mp hz) (h₁.mono fun _ hh hn => hn hh)
  refine ⟨h t (Or.inl rfl),?_⟩
  rw [← rootPolynomial_of_monic hQ hξ,eval_rootPolynomial]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (h _ (Or.inr ⟨i,rfl⟩))

theorem exhaust_plateau (hξ : Q.roots = ↑(List.ofFn ξ)) (ht : z ≠ t)
    (hq : Q.eval z ≠ 0) :
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 z, exhaust ξ t p.1 p.2 = 1 := by
  let f := (atTop : Filter ℕ) ×ˢ 𝓝 z
  have h (x : ℂ) : Tendsto (fun p : ℕ × ℂ => ‖p.2 - x‖) f (𝓝 ‖z-x‖) :=
    (tendsto_snd.sub_const x).norm
  have hu (x : ℂ) (hx : z ≠ x) :
      ∀ᶠ p in f, radial x (innerRadius p.1) p.2 = 0 := by
    filter_upwards [(inner_limit.comp (show Tendsto Prod.fst f atTop from tendsto_fst)).eventually_lt
      (h x) (norm_sub_pos_iff.mpr hx)] with p hp
    exact radial_zero (inner_pos p.1) hp.le
  have hh : ∀ᶠ p in f, ∀ i, radial (ξ i) (innerRadius p.1) p.2 = 0 :=
    eventually_all.mpr fun i => hu _ (labelled_ne hξ hq i)
  have hv : ∀ᶠ p in f, ‖p.2 - t‖ ≤ outer p.1 / 2 := by
    filter_upwards [(outer_limit.comp (show Tendsto Prod.fst f atTop from tendsto_fst)).eventually
      (eventually_ge_atTop (2*(‖z-t‖+1))), (h t).eventually (ge_mem_nhds (lt_add_one _))] with p hp h'
    change 2*(‖z-t‖+1) ≤ outer p.1 at hp
    linarith
  filter_upwards [hv,hu t ht,hh] with p hp ht' h'
  simp [exhaust,radial_one (outer_pos p.1) hp,ht',h']

theorem exhaust_cut (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 1 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hξ : Q.roots = ↑(List.ofFn ξ)) (hc : ∑ i, c i = 0) (ht : weightedField Γ c t = 0) :
    let F := weightedField Γ c
    energyCut F (multiplier k Q t (rationalPart ξ t F)) (exhaust ξ t) := by
  intro F
  have hk' : 0 < k := by omega
  have hM := multiplier_regular hk' hQ hξ t F
  have hn := neutral_cancellation hγ hk' hd hQ hm hq hξ hc ht
  have h₁ := distant_cut hγ hk' hd hQ hm hq c hM (multiplier_far hk hξ hQ ht hn.1 hn.2)
    outer_pos outer_limit
  have h₂ := tip_cut hγ hk' hd hQ hm hq ht hM (multiplier_tip hk hξ hq ht) inner_pos inner_limit
  refine h₁.mul (h₂.compl.mul (energyCut.prod (u := fun j n w =>
    1 - radial (ξ j) (innerRadius n) w) ?_ Finset.univ))
  intro j
  have hx : Q.eval (ξ j) = 0 := (mem_roots hQ.ne_zero).mp
    (Multiset.mem_toFinset.mp (show ξ j ∈ (Q.roots.toFinset : Set ℂ) from
      (rootSet_eq_range hξ).symm ▸ ⟨j,rfl⟩))
  exact (root_cut hγ hk' hd hQ hm hq c hx hM
    (multiplier_root hk' (labelled_ne hξ hq j).symm hx ξ F) inner_pos inner_limit).compl

end HeunSpectralTrees.Energy
