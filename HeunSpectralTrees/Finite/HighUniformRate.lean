module

public import HeunSpectralTrees.Finite.HighStripRate
public import HeunSpectralTrees.Finite.HighClockScale

@[expose] public section

/-! # Control of the angular derivative relative to the field -/

namespace HeunSpectralTrees.Finite.High

open Real Set Topology Filter Strip

noncomputable section

variable {k : ℕ} {r : Radii k} {Γ : Fin (k+1) → ℝ → ℂ} {l : Filter ℝ}

theorem rate_uniform {u : ℝ → ℝ} {c : ℂ} {f : ℂ → ℂ} {b : ℝ → ℂ} (hc : c ≠ 0)
    (hf : Tendsto f (endOf (both k) l) (𝓝 c))
    (hu : Tendsto u l l) (hb : Tendsto b l (𝓝 c)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in l, ∀ φ ∈ Ioo (0:ℝ) (2*π/k),
      ‖1-f (u t + Complex.I*φ)/b t‖ < ε := by
  let L : Filter (ℝ × ℝ) :=
    comap Prod.fst l ⊓ 𝓟 {q | q.2 ∈ Ioo (0:ℝ) (2*π/k)}
  let w : ℝ × ℝ → ℂ := fun q => u q.1 + Complex.I*q.2
  have ht : Tendsto Prod.fst L l := tendsto_comap.mono_left inf_le_left
  have hw : Tendsto w L (endOf (both k) l) := by
    refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_,tendsto_principal.mpr ?_⟩
    · simpa [Function.comp_def,w] using! hu.comp ht
    change ∀ᶠ q in L, w q ∈ both k
    unfold L
    rw [eventually_inf_principal]
    exact Eventually.of_forall fun q hq => by simpa [w,both] using hq
  have ha := (hf.comp hw).div (hb.comp ht) hc
  rw [div_self hc] at ha
  have h := Metric.tendsto_nhds.mp ha ε he
  unfold L at h
  rw [eventually_inf_principal,eventually_comap] at h
  filter_upwards [h] with t ht' φ hφ
  rw [norm_sub_rev,← dist_eq_norm]
  exact ht' (t,φ) rfl hφ

theorem Developing.rate_eq (d : Developing r Γ 0) (i : Fin (k+1)) (t φ : ℝ)
    (hφ : φ ∈ Ioo (0:ℝ) (2*π/k)) :
    let x := r.sectors.clock
    let z : ℂ := r.coordinate i (x.s t)+Complex.I*φ
    let v := r.pullback d.F i (x.s t) φ
    jet x (r.pullback d.F) i t φ + v =
      (1-(-quotient (d.F i) z)/rateScale x i t)*v := by
  let x := r.sectors.clock
  let z : ℂ := r.coordinate i (x.s t)+Complex.I*φ
  have ha := d.analytic i (r.coordinate i (x.s t)) φ (Ioo_subset_Icc_self hφ)
  have hd := (r.dcoordinate_clock i t).ofReal_comp.add_const (Complex.I*φ)
  have he : deriv (fun s => r.pullback d.F i s φ) (x.s t) =
      deriv (d.F i) z*↑((x.ρ i t)⁻¹) :=
    (ha.differentiableAt.hasDerivAt.comp_of_eq _ hd rfl).deriv
  have hn : d.F i z ≠ 0 := d.nonzero i _ _ (Ioo_subset_Icc_self hφ)
  have hρ := Complex.ofReal_ne_zero.mpr (x.hρ i t).ne'
  change deriv (fun s => r.pullback d.F i s φ) (x.s t)*↑(x.s t*x.p t) + d.F i z =
    (1-(-quotient (d.F i) z)/rateScale x i t)*d.F i z
  rw [he,Complex.ofReal_inv,quotient,rateScale_formula,div_div_eq_mul_div]
  field_simp
  ring

end
end HeunSpectralTrees.Finite.High
