module

public import HeunSpectralTrees.Finite.HighTail

@[expose] public section

/-! # Sector speeds and the aggregate differential equation

Starting data are the common arclength parameter and the sector speeds
in the logarithmic coordinate. The average inequalities, derivative
of p and endpoint values are consequences.
-/

namespace HeunSpectralTrees.Finite.High

open Filter Topology Set

noncomputable section

def meanSpeed {k : ℕ} (s : ℝ → ℝ) (ρ : Fin (k+1) → ℝ → ℝ) (t : ℝ) :=
  (∑ j, ρ j t/s t)/(k:ℝ)

structure Sectors (k : ℕ) where
  hk : 5 ≤ k
  s : ℝ → ℝ
  r : Fin (k+1) → ℝ
  ρ : Fin (k+1) → ℝ → ℝ
  hs : ∀ t, 0 < s t
  hρ : ∀ j t, 0 < ρ j t
  hρ' : ∀ j t, ρ j t < r j
  ds : ∀ t, HasDerivAt s (s t*meanSpeed s ρ t) t
  dρ : ∀ j t, HasDerivAt (ρ j) ((1-(ρ j t/r j)^k)*(s t*meanSpeed s ρ t)) t
  sBot : Tendsto s atBot (𝓝 0)
  sTop : Tendsto s atTop atTop
  ρBot : ∀ j, Tendsto (ρ j) atBot (𝓝 0)

private theorem strict_ray {f g : ℝ → ℝ} {a : ℝ} (hd : ∀ t, HasDerivAt f (g t) t)
    (ht : Tendsto f atBot (𝓝 0)) (h : ∀ t, t < a → 0 < g t) : 0 < f a := by
  have hn := strictMonoOn_of_hasDerivWithinAt_pos
    (f := f) (f' := g) (convex_Iic a)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun t e => h t (by rw [interior_Iic] at e; exact e))
  have h1 : a-1 < a := by linarith
  have h2 : 0 ≤ f (a-1) := le_of_tendsto ht ((eventually_le_atBot (a-1)).mono
    fun t e => hn.monotoneOn (mem_Iic.mpr (e.trans h1.le)) (mem_Iic.mpr h1.le) e)
  exact h2.trans_lt (hn (mem_Iic.mpr h1.le) self_mem_Iic h1)

namespace Sectors

variable {k : ℕ} (x : Sectors k)

def p := meanSpeed x.s x.ρ
def A (j : Fin (k+1)) (t : ℝ) := 1-(x.ρ j t/x.r j)^k
def u (j : Fin (k+1)) (t : ℝ) := x.ρ j t/x.s t
def b (t : ℝ) := (∑ j, x.A j t)/(k:ℝ)

include x in
theorem hk0 : 0 < k := (by decide : (0:ℕ) < 5).trans_le x.hk
include x in
theorem hkR : 0 < (k:ℝ) := by exact_mod_cast x.hk0

theorem hr (j : Fin (k+1)) : 0 < x.r j := (x.hρ j 0).trans (x.hρ' j 0)

theorem hp (t : ℝ) : 0 < x.p t :=
  div_pos (Finset.sum_pos (fun j _ => div_pos (x.hρ j t) (x.hs t)) Finset.univ_nonempty) x.hkR

theorem hA (j : Fin (k+1)) (t : ℝ) : 0 < x.A j t :=
  sub_pos.mpr (pow_lt_one₀ (div_pos (x.hρ j t) (x.hr j)).le
    ((div_lt_one (x.hr j)).mpr (x.hρ' j t)) x.hk0.ne')

theorem hA' (j : Fin (k+1)) (t : ℝ) : x.A j t < 1 :=
  sub_lt_self _ (pow_pos (div_pos (x.hρ j t) (x.hr j)) _)

theorem increasing (j : Fin (k+1)) : StrictMono (x.ρ j) :=
  strictMono_of_hasDerivAt_pos (x.dρ j)
    (fun t => mul_pos (x.hA j t) (mul_pos (x.hs t) (x.hp t)))

theorem decreasing (j : Fin (k+1)) : StrictAnti (x.A j) := by
  intro a b hab
  exact sub_lt_sub_left (pow_lt_pow_left₀
    (div_lt_div_of_pos_right (x.increasing j hab) (x.hr j))
    (div_pos (x.hρ j a) (x.hr j)).le x.hk0.ne') _

theorem A_lt_u (j : Fin (k+1)) (t : ℝ) : x.A j t < x.u j t := by
  rw [u,lt_div_iff₀ (x.hs t),← sub_pos]
  refine strict_ray (a := t)
    (fun v => (x.dρ j v).fun_sub ((x.ds v).const_mul (x.A j t))) ?_ ?_
  · simpa using (x.ρBot j).sub (x.sBot.const_mul (x.A j t))
  · intro v hv
    exact sub_pos.mpr (mul_lt_mul_of_pos_right (x.decreasing j hv)
      (mul_pos (x.hs v) (x.hp v)))

theorem u_lt_one (j : Fin (k+1)) (t : ℝ) : x.u j t < 1 := by
  rw [u,div_lt_one (x.hs t),← sub_pos]
  refine strict_ray (a := t) (fun v => (x.ds v).fun_sub (x.dρ j v)) ?_ ?_
  · simpa using x.sBot.sub (x.ρBot j)
  · intro v _
    exact sub_pos.mpr (mul_lt_of_lt_one_left (mul_pos (x.hs v) (x.hp v)) (x.hA' j v))

theorem hb (t : ℝ) : 0 < x.b t :=
  div_pos (Finset.sum_pos (fun j _ => x.hA j t) Finset.univ_nonempty) x.hkR

theorem b_lt_p (t : ℝ) : x.b t < x.p t :=
  div_lt_div_of_pos_right (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun j _ => x.A_lt_u j t)) x.hkR

theorem p_le (t : ℝ) : x.p t ≤ P k := by
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun j _ => (x.u_lt_one j t).le)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,mul_one] at hu
  exact div_le_div_of_nonneg_right hu x.hkR.le

theorem antitone_b : Antitone x.b := fun _ _ h =>
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun j _ => (x.decreasing j).antitone h)) x.hkR.le

theorem du (j : Fin (k+1)) (t : ℝ) :
    HasDerivAt (x.u j) (x.p t*(x.A j t-x.u j t)) t := by
  have hd : HasDerivAt (x.ρ j) (x.A j t*(x.s t*x.p t)) t := x.dρ j t
  have he : HasDerivAt x.s (x.s t*x.p t) t := x.ds t
  convert hd.fun_div he (x.hs t).ne' using 1
  · rfl
  · have := x.hs t
    unfold u
    field_simp

theorem dp (t : ℝ) : HasDerivAt x.p (-(x.p t)*(x.p t-x.b t)) t := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => x.du j t)
  convert hd.div_const (k:ℝ) using 1
  · rfl
  · rw [← Finset.mul_sum, Finset.sum_sub_distrib, mul_div_assoc, sub_div]
    change -(x.p t)*(x.p t-x.b t) = x.p t*(x.b t-x.p t)
    ring

theorem A_bot (j : Fin (k+1)) : Tendsto (x.A j) atBot (𝓝 1) := by
  have hh := (((x.ρBot j).div_const (x.r j)).pow k).const_sub 1
  unfold A
  simpa [x.hk0.ne'] using hh

theorem u_bot (j : Fin (k+1)) : Tendsto (x.u j) atBot (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (x.A_bot j) tendsto_const_nhds
    (fun t => (x.A_lt_u j t).le) (fun t => (x.u_lt_one j t).le)

theorem u_top (j : Fin (k+1)) : Tendsto (x.u j) atTop (𝓝 0) :=
  tendsto_bdd_div_atTop_nhds_zero (Eventually.of_forall fun t => (x.hρ j t).le)
    (Eventually.of_forall fun t => (x.hρ' j t).le) x.sTop

theorem p_bot : Tendsto x.p atBot (𝓝 (P k)) := by
  have he := (tendsto_finsetSum Finset.univ (fun j _ => x.u_bot j)).div_const (k:ℝ)
  unfold p meanSpeed P
  simpa [u] using he

theorem p_top : Tendsto x.p atTop (𝓝 0) := by
  have he := (tendsto_finsetSum Finset.univ (fun j _ => x.u_top j)).div_const (k:ℝ)
  unfold p meanSpeed
  simpa [u] using he

end Sectors
end
end HeunSpectralTrees.Finite.High
