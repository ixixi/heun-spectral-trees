module

public import HeunSpectralTrees.Periods.PeriodLocal
import Mathlib.Tactic.Abel

/-! # A countable description of the germs of all integral cycles -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {z y : ℝ → ℂ}

theorem arc_catalogue (hk : 2 ≤ k) (Q : ℂ[X]) :
    ∃ (A : AddSubgroup (ℂ → ℂ)) (g : ℂ → ℂ → ℂ → ℂ → ℂ),
      (A : Set (ℂ → ℂ)).Countable ∧
      ∀ t z y, OrdinaryArc k Q t z y →
        representedAt A t (fun s => etaGerm k t z y s -
          (g t (z 1) (y 1) s - g t (z 0) (y 0) s)) := by
  obtain ⟨A,B,hA,hB,hc⟩ := period_catalogue (show 0 < k by omega) Q
  choose! P hP hp using hB
  let g := fun t z y s => P (t,z,y) s z
  refine ⟨A,g,hA,?_⟩
  intro t z y h
  let G := fun x => g t (z x) (y x)
  let f := fun x => arcIntegral k t z y x - G x
  have he (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      ∀ᶠ a in 𝓝[Icc 0 1] x, representedAt A t (f a-f x) := by
    filter_upwards [h.local_exact hk hx (hp _ (h.regular x hx)),self_mem_nhdsWithin]
      with a ha ha'
    have hd := hc t (z a) (y a) (h.regular a ha') _ (hP _ (h.regular x hx))
      _ (hP _ (h.regular a ha')) ha.1 (hp _ (h.regular a ha'))
    apply hd.congr
    filter_upwards [ha.2] with s hs
    simp only [f,G,g,Pi.sub_apply]
    rw [sub_sub_sub_comm,hs]
    abel
  apply (represented_transport he).congr
  filter_upwards [h.shift hk] with s hs
  simp only [f,G,g,Pi.sub_apply,arcIntegral,intervalIntegral.integral_same,hs.2.2]
  abel

/-- A finite integral chain of C¹ pieces on the regular cover, with zero
boundary. Equality of the finite boundaries is tested on all functions. -/
def IntegralPeriod (k : ℕ) (Q : ℂ[X]) (t : ℂ) (p : ℂ → ℂ) : Prop :=
  ∃ (m : ℕ) (z y : Fin m → ℝ → ℂ) (n : Fin m → ℤ),
    (∀ i, OrdinaryArc k Q t (z i) (y i)) ∧
    (∀ f : ℂ → ℂ → ℂ, ∑ i, (n i : ℂ)*(f (z i 1) (y i 1) - f (z i 0) (y i 0)) = 0) ∧
    ∀ᶠ s in 𝓝 t, p s = ∑ i, (n i : ℂ)*etaGerm k t (z i) (y i) s

theorem IntegralPeriod.analytic {p : ℂ → ℂ} (h : IntegralPeriod k Q t p) :
    AnalyticAt ℂ p t := by
  obtain ⟨m,z,y,n,ha,_,hp⟩ := h
  apply AnalyticAt.congr (f := fun s => ∑ i, (n i : ℂ) * etaGerm k t (z i) (y i) s)
    _ (EventuallyEq.symm hp)
  apply Finset.analyticAt_fun_sum
  intro i _
  obtain ⟨hz,hy⟩ := (ha i).continuous
  exact analyticAt_const.mul (compact_action k hz hy (ha i).smooth
    (fun x hx => ((ha i).regular x hx).1)).2.1

theorem countable_periods (hk : 2 ≤ k) (Q : ℂ[X]) :
    ∃ S : Set (ℂ → ℂ), S.Countable ∧ ∀ t p, IntegralPeriod k Q t p →
      ∃ g ∈ S, p =ᶠ[𝓝 t] g := by
  obtain ⟨A,g,hA,hg⟩ := arc_catalogue hk Q
  refine ⟨A,hA,?_⟩
  intro t p hp
  obtain ⟨m,z,y,n,ha,hb,he⟩ := hp
  choose f hf hf' using fun i => hg t (z i) (y i) (ha i)
  refine ⟨∑ i, n i • f i,A.sum_mem (fun i _ => A.zsmul_mem (hf i) _),?_⟩
  filter_upwards [he,eventually_all.mpr hf'] with s hs hs'
  rw [hs,Finset.sum_apply]
  have hc := hb (fun u v => g t u v s)
  calc
    _ = (∑ i, (n i : ℂ) * etaGerm k t (z i) (y i) s) -
        ∑ i, (n i : ℂ) * (g t (z i 1) (y i 1) s - g t (z i 0) (y i 0) s) := by rw [hc,sub_zero]
    _ = _ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply,zsmul_eq_mul,← mul_sub,hs' i]

end HeunSpectralTrees.Periods
