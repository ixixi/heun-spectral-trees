module

public import HeunSpectralTrees.Finite.HighSector
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! The cap from the sector equation by differentiation in the common coordinate. -/

namespace HeunSpectralTrees.Phase
open HeunSpectralTrees.Finite.High
open Real Filter Topology

noncomputable section

def capV (k : ℕ) (w : ℝ) := exp (-((k:ℝ)*(1/w-1)))
def capL (k : ℕ) (w : ℝ) := -log (1-capV k w)/k
def capT (k : ℕ) (w : ℝ) :=
  if w < 1 then min 1 (capV k w/w + capL k w/((k:ℝ)+1)) else 1

variable {k : ℕ} (x : Sectors k) (j : Fin (k+1))

theorem dA (t : ℝ) : HasDerivAt (x.A j)
    (-((k:ℝ)*(1-x.A j t)*x.A j t*x.p t/x.u j t)) t := by
  have hd : HasDerivAt (x.ρ j) (x.A j t*(x.s t*x.p t)) t := x.dρ j t
  have hρ := x.hρ j t
  have hs := x.hs t
  have hr := x.hr j
  have e : 1-x.A j t = (x.ρ j t/x.r j)^(k-1)*(x.ρ j t/x.r j) := by
    rw [← pow_succ,Nat.sub_add_cancel x.hk0]
    unfold Sectors.A
    ring
  convert (((hd.div_const (x.r j)).pow k).const_sub 1) using 1
  · rfl
  · rw [e,Sectors.u]
    field_simp

theorem dlogZ (t : ℝ) :
    HasDerivAt (fun v => log (x.ρ j v/x.r j)) (x.p t*x.A j t/x.u j t) t := by
  have hd : HasDerivAt (x.ρ j) (x.A j t*(x.s t*x.p t)) t := x.dρ j t
  have hv := x.hρ j t
  have hs := x.hs t
  have hr := x.hr j
  convert (hd.div_const (x.r j)).log (div_pos hv hr).ne' using 1
  unfold Sectors.u
  field_simp

def capGap (t : ℝ) := (k:ℝ)*(1/x.u j t-1) + log (x.A j t)

theorem dcapGap (t : ℝ) : HasDerivAt (capGap x j)
    ((k:ℝ)*x.p t*x.A j t*(x.u j t-1)/(x.u j t)^2) t := by
  have hA := x.hA j t
  have hu := hA.trans (x.A_lt_u j t)
  have h := (((((hasDerivAt_const t (1:ℝ)).div (x.du j t) hu.ne').sub_const 1).const_mul
    (k:ℝ)).add ((dA x j t).log hA.ne'))
  convert h using 1
  · rfl
  · field_simp
    ring

theorem gap_nonpos (t : ℝ) : capGap x j t ≤ 0 := by
  have hd : Antitone (capGap x j) := by
    refine antitone_of_deriv_nonpos (fun t => (dcapGap x j t).differentiableAt) ?_
    intro v
    rw [(dcapGap x j v).deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (by positivity) (x.hp v).le)
        (x.hA j v).le) (sub_nonpos.mpr (x.u_lt_one j v).le)) (sq_nonneg _)
  have h0 : Tendsto (capGap x j) atBot (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := (1:ℝ))).div (x.u_bot j) one_ne_zero).sub_const 1)
    simpa only [one_div_one,sub_self,mul_zero,log_one,add_zero] using! (h.const_mul (k:ℝ)).add ((x.A_bot j).log one_ne_zero)
  exact ge_of_tendsto h0 ((eventually_le_atBot t).mono fun _ e => hd e)

theorem cap_inverse (t : ℝ) : 1/x.u j t-1 ≤ -log (x.A j t)/k := by
  rw [le_div_iff₀ x.hkR]
  have h := gap_nonpos x j t
  unfold capGap at h
  linarith

theorem cap_A (t : ℝ) : x.A j t ≤ capV k (x.u j t) := by
  apply (log_le_iff_le_exp (x.hA j t)).mp
  have h := gap_nonpos x j t
  unfold capGap at h
  linarith

theorem capV_lt {w : ℝ} (hk : 0 < k) (hw : 0 < w) (hw' : w < 1) : capV k w < 1 := by
  rw [capV,exp_lt_one_iff,neg_lt_zero]
  exact mul_pos (by exact_mod_cast hk) (sub_pos.mpr ((one_lt_div hw).mpr hw'))

theorem cap_log (t : ℝ) : -log (x.ρ j t/x.r j) ≤ capL k (x.u j t) := by
  have hu := (x.hA j t).trans (x.A_lt_u j t)
  have hh := Real.log_le_log (sub_pos.mpr (capV_lt x.hk0 hu (x.u_lt_one j t)))
    (sub_le_sub_left (cap_A x j t) 1)
  rw [Sectors.A,sub_sub_cancel,Real.log_pow] at hh
  rw [capL,le_div_iff₀ x.hkR]
  linarith


theorem capV_le {w u : ℝ} (hw : 0 < w) (hu : w ≤ u) : capV k w ≤ capV k u := by
  rw [capV,capV,exp_le_exp,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (one_div_le_one_div_of_le hw hu) le_rfl) (by positivity)

theorem capL_le {w u : ℝ} (hk : 0 < k) (hw : 0 < w) (hu : w ≤ u) (hu' : u < 1) :
    capL k w ≤ capL k u := by
  unfold capL
  exact div_le_div_of_nonneg_right (neg_le_neg (log_le_log
    (sub_pos.mpr (capV_lt hk (hw.trans_le hu) hu')) (sub_le_sub_left (capV_le hw hu) 1)))
    (by positivity)

theorem capV_div_le {w u : ℝ} (hk : 0 < k) (hw : 0 < w) (hu : w ≤ u) (hu' : u < 1) :
    capV k w/w ≤ capV k u/u := by
  have h := hw.trans_le hu
  have he := Real.log_le_sub_one_of_pos (div_pos h hw)
  rw [Real.log_div h.ne' hw.ne'] at he
  have hm : u/w-1 ≤ (k:ℝ)*(1/w-1/u) := by
    have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr (hu'.le.trans h1)) (sub_nonneg.mpr hu)]
  unfold capV
  rw [← Real.log_le_log_iff (div_pos (exp_pos _) hw) (div_pos (exp_pos _) h),
    Real.log_div (exp_pos _).ne' hw.ne',Real.log_div (exp_pos _).ne' h.ne',
    log_exp,log_exp]
  linarith

theorem capT_le_one (u : ℝ) : capT k u ≤ 1 := by
  unfold capT
  split
  · exact min_le_left ..
  · exact le_rfl

theorem capT_le {w u : ℝ} (hk : 0 < k) (hw : 0 < w) (hu : w ≤ u) :
    capT k w ≤ capT k u := by
  by_cases h : u < 1
  · rw [capT,capT,ite_eq_left (hu.trans_lt h),ite_eq_left h]
    exact min_le_min le_rfl (add_le_add (capV_div_le hk hw hu h)
      (div_le_div_of_nonneg_right (capL_le hk hw hu h) (by positivity)))
  · rw [show capT k u = 1 by simp [capT,h]]
    exact capT_le_one _

def width (t : ℝ) := x.u j t/((k:ℝ)*x.p t)

theorem width_pos (t : ℝ) : 0 < width x j t :=
  div_pos ((x.hA j t).trans (x.A_lt_u j t)) (mul_pos x.hkR (x.hp t))

theorem width_pair {l : Fin (k+1)} (hjl : j ≠ l) (t : ℝ) :
    width x j t + width x l t ≤ 1 := by
  rw [width,width,← add_div,div_le_one (mul_pos x.hkR (x.hp t))]
  have e : (k:ℝ)*x.p t = ∑ i, x.u i t :=
    mul_div_cancel₀ _ x.hkR.ne'
  rw [e,← Finset.sum_pair (f := fun i => x.u i t) hjl]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ => ((x.hA i t).trans (x.A_lt_u i t)).le)

end
end HeunSpectralTrees.Phase
