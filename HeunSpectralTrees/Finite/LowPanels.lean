module

public import HeunSpectralTrees.Finite.LowLogChange
public import HeunSpectralTrees.Finite.LowClosedArea
public import HeunSpectralTrees.LowRadial.Exterior

@[expose] public section

/-! # The strips partition one logarithmic turn -/

namespace HeunSpectralTrees.Finite.Low

open MeasureTheory Set Complex HeunSpectralTrees.LowRadial
open scoped Real

noncomputable section

theorem panel_add (h : ℝ × ℝ → ℝ) (n : ℕ) (t : ℕ → ℝ)
    (ht : ∀ i : Fin n, t i.val ≤ t (i.val+1))
    (hi : ∀ i : Fin n, IntegrableOn h (logPanel (t i.val) (t (i.val+1)))) :
    t 0 ≤ t n ∧ IntegrableOn h (logPanel (t 0) (t n)) ∧
      (∫ p in logPanel (t 0) (t n), h p) =
        ∑ i : Fin n, ∫ p in logPanel (t i.val) (t (i.val+1)), h p := by
  induction n generalizing t with
  | zero => simp [logPanel]
  | succ n ih =>
    obtain ⟨hu,hv,he⟩ := ih (fun i => t (i+1)) (fun i => ht i.succ) (fun i => hi i.succ)
    have ht₀ : t 0 ≤ t 1 := ht 0
    have hs : logPanel (t 0) (t (n+1)) = logPanel (t 0) (t 1) ∪ logPanel (t 1) (t (n+1)) := by
      unfold logPanel
      rw [← prod_union,Ioc_union_Ioc_eq_Ioc ht₀ hu]
    have hd : Disjoint (logPanel (t 0) (t 1)) (logPanel (t 1) (t (n+1))) :=
      Set.disjoint_left.mpr fun _ hx hy => (not_lt.mpr hx.2.2) hy.2.1
    rw [hs,Fin.sum_univ_succ]
    refine ⟨ht₀.trans hu,(hi 0).union hv,?_⟩
    rw [setIntegral_union hd (MeasurableSet.univ.prod measurableSet_Ioc) (hi 0) hv]
    exact congrArg (_+·) he

variable {k : ℕ} {Q : Fin (k+1) → ℂ}

def panelEdge (Q : Fin (k+1) → ℂ) (n : ℕ) :=
  if h : n < k+1 then (Q ⟨n,h⟩).im else (Q 0).im + 2*π

theorem panel_lo (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) : panelEdge Q i.val = lo Q i := by
  rw [panelEdge,dite_eq_left i.isLt]
  rfl

theorem panel_hi (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) :
    panelEdge Q (i.val+1) = hi Q i := by
  by_cases he : i = Fin.last k
  · subst i
    simp [hi,panelEdge]
  have hh := lt_of_le_of_ne i.le_last he
  rw [hi,ite_eq_right he,add_zero,panelEdge,dite_eq_left (by omega)]
  congr 2
  exact Fin.ext (Fin.val_add_one_of_lt hh).symm

theorem panel_restrict (a b : ℝ) :
    (volume : Measure (ℝ × ℝ)).restrict (logPanel a b) = volume.restrict (sectorStrip a b) := by
  change (volume.prod volume).restrict ((univ : Set ℝ) ×ˢ Ioc a b) =
    (volume.prod volume).restrict ((univ : Set ℝ) ×ˢ Ioo a b)
  rw [← Measure.prod_restrict,← Measure.prod_restrict,restrict_Ioo_eq_restrict_Ioc]

def etaSquare (Q : Fin (k+1) → ℂ) (z : ℂ) :=
  ‖z ^ (((k:ℝ)⁻¹-1:ℝ):ℂ) * ∏ j, (1-z/exp (Q j)) ^ ((-(k:ℝ)⁻¹:ℝ):ℂ)‖^2

theorem log_square (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) :
    logDensity (etaSquare Q) = sectorSquare (eta Q i) := by
  funext p
  rw [logDensity,sectorSquare,etaSquare,eta_norm,norm_mul,norm_prod,← mul_pow]
  simp_rw [norm_cpow_real,exp_sub]
  rw [norm_exp,← mul_assoc,← Real.exp_mul,← Real.exp_add]
  congr 3
  simp [div_eq_mul_inv]
  ring

theorem radial_energy_plane (hQ : Good Q)
    (d : ∀ i, SectorData (eta Q i) (lo Q i) (hi Q i)) :
    (∫ z, etaSquare Q z) = radialEnergy Q := by
  have hs (i : Fin (k+1)) : IntegrableOn (logDensity (etaSquare Q))
      (logPanel (panelEdge Q i.val) (panelEdge Q (i.val+1))) := by
    rw [panel_lo,panel_hi,log_square Q i,IntegrableOn,panel_restrict]
    rcases (sector_nonempty hQ i).eq_or_lt with he|he
    · simp [sectorStrip,he]
    exact ((d i).sector_area he).2.1
  have h := (panel_add _ (k+1) _ (fun i => by
    rw [panel_lo,panel_hi];exact sector_nonempty hQ i) hs).2.2
  have h₀ : panelEdge Q 0 = (Q 0).im := by simp [panelEdge]
  have h₁ : panelEdge Q (k+1) = (Q 0).im+2*π := by simp [panelEdge]
  rw [h₀,h₁] at h
  rw [log_change (Q 0).im,h,radialEnergy]
  apply Finset.sum_congr rfl
  intro i _
  rw [panel_lo,panel_hi,panel_restrict,log_square Q i]
  rfl

end
end HeunSpectralTrees.Finite.Low
