module

public import HeunSpectralTrees.LowContact.SectorChart
public import HeunSpectralTrees.LowContact.AxisCauchy

@[expose] public section

/-! # The Cauchy formula on both halves of a sector -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Hull
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial


open HeunSpectralTrees.Finite.High.Strip
open scoped ComplexConjugate

variable {k : ℕ} {A B : Fin (k+1) → ℂ → ℂ} {ℓ r : Fin (k+1) → ℝ}
  {γ : Fin (k+1) → ℝ → ℂ} {T : ℂ} {U : Set ℂ} {f : ℂ → ℂ}

structure PlaneChart (U : Set ℂ) (A : ℂ → ℂ) : Prop where
  regular : DifferentiableOn ℂ A U
  closed : ContinuousOn A (closure U)
  separate : ∀ a ∈ U, ∀ z ∈ closure U, z ≠ a → A z ≠ A a
  derivative : ∀ a ∈ U, deriv A a ≠ 0
  far : ∀ M : ℝ, ∃ R : ℝ, ∀ w ∈ closure U, R < w.re → M < ‖A w‖

theorem from_plane (hf : PlaneChart U f) (he : W T=U) (h : T.im ≠ 0) :
    Chart T f := by
  subst U
  refine ⟨hf.regular,hf.closed,hf.separate,hf.derivative,?_⟩
  intro M
  obtain ⟨R,hR⟩ := hf.far M
  filter_upwards [eventually_gt_atTop (R+|T.re|),eventually_ge_atTop 0] with b hb hb' t ht
  apply hR _ (grid_closed h hb' ht)
  have hz : -|T.re| ≤ t*T.re :=
    calc
      _ ≤ t*(-|T.re|) := by nlinarith [abs_nonneg T.re,ht.2]
      _ ≤ _ := mul_le_mul_of_nonneg_left (neg_abs_le _) ht.1
  simp only [grid,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero]
  linarith

structure SectorChain (k : ℕ) (r ℓ : Fin (k+1) → ℝ) (A B : Fin (k+1) → ℂ → ℂ)
    (γ : Fin (k+1) → ℝ → ℂ) : Prop where
  order : 1 < k
  lengths : ∀ j, 0 < ℓ j
  height : ∀ j, r j*π/k=ℓ j*sin (π/k)
  upper : ∀ j, PlaneChart (H k (r j)) (A j)
  lower : ∀ j, PlaneChart (conj '' H k (r j)) (B j)
  base : ∃ σ : Equiv.Perm (Fin (k+1)), ∀ j, ∀ u : ℝ, 0 ≤ u → A j u = B (σ j) u
  top : ∀ j, ∀ u : ℝ, 0 ≤ u →
    A j (apexTip k (ℓ j)+u)=B j (conj (apexTip k (ℓ j))+u)
  first : ∀ j, ∀ t ∈ time, A j (t*apexTip k (ℓ j))=γ j t
  second : ∀ j, ∀ t ∈ time, B j (t*conj (apexTip k (ℓ j)))=γ j t

theorem SectorChain.joined (h : SectorChain k r ℓ A B γ) :
    Joined (fun j => apexTip k (ℓ j)) (fun j => conj (apexTip k (ℓ j))) A B ℓ γ (sin (π/k)) := by
  have hs := tip_sine h.order
  have hu (j) : 0 < (apexTip k (ℓ j)).im := by
    rw [apexTip_im];exact mul_pos (h.lengths j) hs
  have hl (j) : (conj (apexTip k (ℓ j))).im < 0 := by simp [hu]
  have he (j) := tip_chart h.order (h.lengths j) (h.height j)
  exact ⟨hs,hu,hl,fun j => apexTip_gap _ _,
    fun j => from_plane (h.upper j) (he j) (hu j).ne',
    fun j => from_plane (h.lower j) ((W_lower _).trans (by rw [he j])) (hl j).ne,
    h.base,h.top,h.first,h.second⟩

variable {j : Fin (k+1)} {a : ℂ}

theorem SectorChain.on_upper (h : SectorChain k r ℓ A B γ) (ha : a ∈ H k (r j))
    (hi : ∀ i, i ≠ j → ∀ w ∈ closure (H k (r i)), A i w ≠ A j a)
    (hn : ∀ i, ∀ w ∈ closure (conj '' H k (r i)), B i w ≠ A j a) :
    axisField ℓ γ (A j a) = (π:ℂ)/(sin (π/k)) / deriv (A j) a := by
  have he (i) := tip_chart h.order (h.lengths i) (h.height i)
  apply upper_value h.joined
  · rwa [he j]
  · intro i hm
    rw [he i];exact hi i hm
  · intro i
    rw [W_lower,he i];exact hn i

theorem SectorChain.on_lower (h : SectorChain k r ℓ A B γ) (ha : a ∈ conj '' H k (r j))
    (hi : ∀ i, i ≠ j → ∀ w ∈ closure (conj '' H k (r i)), B i w ≠ B j a)
    (hn : ∀ i, ∀ w ∈ closure (H k (r i)), A i w ≠ B j a) :
    axisField ℓ γ (B j a) = (π:ℂ)/(sin (π/k)) / deriv (B j) a := by
  have he (i) := tip_chart h.order (h.lengths i) (h.height i)
  apply lower_value h.joined
  · rwa [W_lower,he j]
  · intro i hm
    rw [W_lower,he i];exact hi i hm
  · intro i
    rw [he i];exact hn i

end HeunSpectralTrees.LowContact.Hull
