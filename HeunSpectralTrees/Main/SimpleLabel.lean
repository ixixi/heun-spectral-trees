module

public import HeunSpectralTrees.Main.StartNull
public import HeunSpectralTrees.Geometry.StableLabels
public import HeunSpectralTrees.Geometry.MovingVelocity

/-! # Velocity labels at the regular point left by a simple cancellation -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open MeasureTheory Set Filter Metric Polynomial Geometry
open scoped Topology

variable {k : ℕ} {P : ℂ[X]} {t a : ℂ} {γ δ : ℝ → ℂ} {g : ℂ → ℂ} {τ s : ℝ}

theorem RegularStart.velocity_pow (h : RegularStart k P t) (hk : 0 < k)
    (hγ : IsShortestRay k (moving P t) t γ) (hs : 0 < s) :
    deriv γ s ^ k = P.eval (γ s) := by
  have h₁ := hγ.arclength hk h.degree h.monic h.mult hs
  have h₂ := (hγ.regular hk h.degree h.mult hs).1
  rw [moving,eval_mul,eval_sub,eval_X,eval_C] at h₁
  exact mul_left_cancel₀ (sub_ne_zero.mpr h₂) h₁

theorem RegularStart.simple_label (h : RegularStart (k+1) P t)
    (hγ : IsShortestRay (k+1) (moving P t) t γ)
    (hc : ∀ r ∈ Icc 0 τ, P.eval (γ r) ∈ rootChart (k+1) g)
    (hs : s ∈ Ioc 0 τ) :
    branchLabel k g (deriv γ s) = branchLabel k g (deriv γ τ) := by
  let q := fun r => branchLabel k g (deriv γ r)
  have he (r) (hr : r ∈ Ioc 0 τ) : deriv γ r ^ (k+1) ∈ rootChart (k+1) g :=
    by rw [h.velocity_pow (Nat.succ_pos _) hγ hr.1]; exact hc _ ⟨hr.1.le,hr.2⟩
  have hcon : ContinuousOn q (Ioc 0 τ) := fun r hr =>
    ((continuousAt_branchLabel (he r hr)).comp'
      (hγ.acceleration (Nat.succ_pos _) h.degree h.mult hr.1).continuousAt).continuousWithinAt
  have hfin : (q '' Ioc 0 τ).Finite := by
    apply (nthRootsFinset (k+1) (1:ℂ)).finite_toSet.subset
    rintro _ ⟨r,hr,rfl⟩
    exact branchLabel_mem (he _ hr)
  have hsub : (q '' Ioc 0 τ).Subsingleton := Set.not_nontrivial_iff.mp fun hn =>
    (isPreconnected_Ioc.image q hcon).infinite_of_nontrivial hn hfin
  exact hsub (mem_image_of_mem q hs)
    (mem_image_of_mem q (right_mem_Ioc.mpr (hs.1.trans_le hs.2)))

theorem RegularStart.from_label (h : RegularStart (k+1) P t)
    (hγ : IsShortestRay (k+1) (moving P t) t γ)
    (hc : ∀ r ∈ Icc 0 τ, P.eval (γ r) ∈ rootChart (k+1) g)
    (hτ : 0 < τ) :
    ∃ a, a^(k+1) = P.eval t ∧
      Tendsto (tipPosition (k+1) (k+1) t γ) (𝓝[>] 0) (𝓝 a) ∧
      a / g (P.eval t) = branchLabel k g (deriv γ τ) := by
  have hk := Nat.succ_pos k
  have hm : moving P t = (X-C t)^1 * P := by rw [pow_one]; rfl
  obtain ⟨a,_,hp,hx⟩ := hγ.tip_coefficient hk h.degree h.monic h.mult hm h.nonzero
    (show 1+(k+1)=k+1+1 by omega) hk
  have hk' : ((k+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [div_self hk',one_pow,one_mul] at hp
  refine ⟨a,hp,hx,?_⟩
  have ha : a^(k+1) ∈ rootChart (k+1) g := by
    simpa only [hγ.1 0 le_rfl,hp] using hc 0 (left_mem_Icc.mpr hτ.le)
  have hv := (hγ.simple_velocity hk h.degree h.monic h.mult hm h.nonzero hx).2
  rw [← hp,← branchLabel]
  apply tendsto_nhds_unique_of_eventuallyEq ((continuousAt_branchLabel ha).tendsto.comp hv)
    tendsto_const_nhds
  filter_upwards [Ioo_mem_nhdsGT hτ] with r hr
  exact h.simple_label hγ hc ⟨hr.1,hr.2.le⟩

theorem RegularStart.eq_of_velocity_label (h : RegularStart (k+1) P t)
    (hγ : IsShortestRay (k+1) (moving P t) t γ)
    (hδ : IsShortestRay (k+1) (moving P t) t δ)
    (hτ : 0 < τ) (hc : ∀ p, IsShortestRay (k+1) (moving P t) t p →
      ∀ r ∈ Icc 0 τ, P.eval (p r) ∈ rootChart (k+1) g)
    (he : branchLabel k g (deriv γ τ) = branchLabel k g (deriv δ τ)) : γ = δ := by
  obtain ⟨a,ha,hx,h₁⟩ := h.from_label hγ (hc _ hγ) hτ
  obtain ⟨b,_,hy,h₂⟩ := h.from_label hδ (hc _ hδ) hτ
  have hn := (hc _ hγ 0 (left_mem_Icc.mpr hτ.le)).2.2
  rw [hγ.1 0 le_rfl] at hn
  have hab := (div_left_inj' hn).mp (h₁.trans (he.trans h₂.symm))
  subst b
  have hm : moving P t = (X-C t)^1 * P := by rw [pow_one]; rfl
  refine hγ.eq_of_tip_coefficient hδ (Nat.succ_pos _) h.degree h.monic h.mult hm h.nonzero
    (show 1+(k+1)=k+1+1 by omega) (Nat.succ_pos _) ?_ hx hy
  rw [ha,div_self (show ((k+1:ℕ):ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero k), one_pow,one_mul]

end HeunSpectralTrees.Planar
