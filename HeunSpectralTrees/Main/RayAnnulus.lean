module

public import HeunSpectralTrees.Main.RayProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Vanishing boundary terms at both ends of the rays -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Geometry Set Filter Topology Bornology

variable {k : ℕ} {Q : ℂ[X]} {t x : ℂ} {ξ : Fin (k+1) → ℂ}
variable {ι : Type*} [Fintype ι] {Γ : ι → ℝ → ℂ} {c : ι → ℂ}
variable {M : ℂ → ℂ} {R : ℕ → ℝ}

theorem multiplier_regular (hk : 0 < k) (hQ : Q.Monic)
    (hξ : Q.roots = ↑(List.ofFn ξ)) (t : ℂ) (F : ℂ → ℂ) :
    ∀ᶠ z in cofinite, ContinuousAt (multiplier k Q t (rationalPart ξ t F)) z := by
  filter_upwards [((Q.roots.toFinset.finite_toSet).insert t).compl_mem_cofinite] with z hz
  have ht : z ≠ t := fun h => hz (Or.inl h)
  have hq : Q.eval z ≠ 0 := fun h => hz (Or.inr (Multiset.mem_toFinset.mpr
    ((mem_roots hQ.ne_zero).mpr h)))
  exact (multiplier_law hk ht hq (rational_analytic hξ ht hq F)).1.continuousAt

theorem tip_cut (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (ht : weightedField Γ c t = 0)
    (hM : ∀ᶠ z in cofinite, ContinuousAt M z)
    (hb : ∃ B : ℝ, 0 < B ∧ ∀ᶠ z in 𝓝[≠] t, ‖z-t‖ * ‖M z‖ ≤ B)
    (hp : ∀ n, 0 < R n) (hr : Tendsto R atTop (𝓝 0)) :
    energyCut (weightedField Γ c) M (fun n => radial t (R n)) := by
  refine ⟨fun n => radial_smooth _ _,fun n z => radial_range _ _ _,?_⟩
  intro A hA
  obtain ⟨B,hB,hb⟩ := hb
  obtain ⟨C,hC,hc⟩ := radial_bound
  have h : ∀ᶠ n in atTop, DiskTest (transition M t (R n) (A n)) t (R n) (2*B*C) := by
    filter_upwards [small_annuli hr ((hM.filter_mono (nhdsNE_le_cofinite t)).and hb)] with n hn
    exact transition_disk (hp n) hB.le hC.le (fun z => hc _ _ z (hp n))
      (hn (hp n)) (hA n).1 (hA n).2
  refine ⟨?_,shrink_cancelled hγ hk hd hQ hm hq c ht h hr⟩
  filter_upwards [h] with n hn
  exact weighted_integral hγ hk hd hQ hm hq c hn.compact hn.cont

theorem distant_cut (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0) (c : ι → ℂ)
    (hM : ∀ᶠ z in cofinite, ContinuousAt M z)
    (hb : ∃ B : ℝ, 0 < B ∧ ∀ᶠ z in cobounded ℂ, ‖z-t‖ * ‖M z‖ ≤ B)
    (hp : ∀ n, 0 < R n) (hr : Tendsto R atTop atTop) :
    energyCut (weightedField Γ c) M (fun n => radial t (R n)) := by
  refine ⟨fun n => radial_smooth _ _,fun n z => radial_range _ _ _,?_⟩
  intro A hA
  obtain ⟨B,hB,hb⟩ := hb
  obtain ⟨C,hC,hc⟩ := radial_bound
  have h : ∀ᶠ n in atTop, DiskTest (transition M t (R n) (A n)) t (R n) (2*B*C) := by
    filter_upwards [large_annuli t hr ((hM.filter_mono (Bornology.le_cofinite ℂ)).and hb)] with n hn
    exact transition_disk (hp n) hB.le hC.le (fun z => hc _ _ z (hp n))
      hn (hA n).1 (hA n).2
  refine ⟨?_,spread_weighted hγ hk hd hQ hm hq c h hr⟩
  filter_upwards [h] with n hn
  exact weighted_integral hγ hk hd hQ hm hq c hn.compact hn.cont

theorem root_cut (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0) (c : ι → ℂ)
    (hx : Q.eval x = 0) (hM : ∀ᶠ z in cofinite, ContinuousAt M z)
    (hb : Tendsto (fun z => ‖z-x‖ * ‖M z‖) (𝓝[≠] x) (𝓝 0))
    (hp : ∀ n, 0 < R n) (hr : Tendsto R atTop (𝓝 0)) :
    energyCut (weightedField Γ c) M (fun n => radial x (R n)) := by
  refine ⟨fun n => radial_smooth _ _,fun n z => radial_range _ _ _,?_⟩
  intro A hA
  obtain ⟨C,hC,hc⟩ := radial_bound
  have h (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, DiskTest (transition M x (R n) (A n)) x (R n) ε := by
    have hB : 0 < ε / (2*C) := by positivity
    have hm' := (hM.filter_mono (nhdsNE_le_cofinite x)).and (hb.eventually (ge_mem_nhds hB))
    filter_upwards [small_annuli hr hm'] with n hn
    have hh := transition_disk (hp n) hB.le hC.le (fun z => hc _ _ z (hp n))
      (hn (hp n)) (hA n).1 (hA n).2
    rwa [show 2*(ε / (2*C))*C = ε by field_simp] at hh
  have ha : ∀ i s, 0 < s → x ≠ Γ i s := by
    intro i s hs he
    exact (hγ i |>.regular hk hd hm hs).2 (he ▸ hx)
  refine ⟨?_,shrink_small hγ hk hd hQ hm hq ha c h hr⟩
  filter_upwards [h 1 one_pos] with n hn
  exact weighted_integral hγ hk hd hQ hm hq c hn.compact hn.cont

end HeunSpectralTrees.Energy
