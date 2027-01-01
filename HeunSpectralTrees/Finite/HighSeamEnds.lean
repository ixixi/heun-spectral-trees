module

public import HeunSpectralTrees.Finite.HighSeamValues

@[expose] public section

/-! # Uniform estimates with derivative data required only on open sectors -/

namespace HeunSpectralTrees.Finite.High

open Real Set Filter Topology Velocity

noncomputable section

variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)} {v : Trace x j l}

open scoped Classical in
def boundaries (x : Sectors k) (e : Equiv.Perm (Fin (k+1))) : Exceptional where
  points t := insert (2*π) (Finset.univ.image (cut (lengths x e t)))
  stable t y h := by
    have hn : y ≠ 2*π := fun he => h (Finset.mem_insert.mpr (Or.inl he))
    have hf (i : Fin (k+1)) : ∀ᶠ s in 𝓝 t, cut (lengths x e s) i ≠ y := by
      have he : cut (lengths x e t) i ≠ y := fun he => h (Finset.mem_insert.mpr
        (Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩)))
      have hd := HasDerivAt.fun_sum (u := Finset.Iio i) (fun j _ => dlengths x e t j)
      exact hd.continuousAt.eventually_ne he
    filter_upwards [eventually_all.mpr hf] with s hs hy
    rcases Finset.mem_insert.mp hy with he|he
    · exact hn he
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
    exact hs i hi

theorem open_sector (x : Sectors k) (e : Equiv.Perm (Fin (k+1))) (t : ℝ)
    {y : ℝ} (hy : y ∈ Icc 0 (2*π)) (hn : y ∉ (boundaries x e).points t) :
    ∃ i : Fin (k+1), ∃ φ ∈ Ioo (0:ℝ) (2*π/k), theta x e i φ t = y := by
  classical
  have hz : y ≠ 2*π := fun he => hn (Finset.mem_insert.mpr (Or.inl he))
  obtain ⟨i,hi⟩ := cover (w := lengths x e t) (z := y)
    (by rw [lengths_sum]; exact ⟨hy.1,lt_of_le_of_ne hy.2 hz⟩)
  have he : cut (lengths x e t) i ≠ y := fun h => hn (Finset.mem_insert.mpr
    (Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩)))
  exact ⟨i,inside_angle x e t i ⟨lt_of_le_of_ne hi.1 he,hi.2⟩⟩

def EndValues (G : ℝ → ℝ → ℂ) (L : Filter ℝ) (c : ℂ) : Prop :=
  TendstoUniformlyOn (fun t w => G t (2*π*w)) (fun w => c*phaseFactor (-1) (2*π*w))
    L (Icc (0:ℝ) 1)

theorem Transported.end_of_interiors (u : Transported v)
    (e : Equiv.Perm (Fin (k+1))) {L : Filter ℝ} {c : ℂ} (hg : EndValues u.G L c)
    (hd : ∀ ε > 0, ∀ᶠ t in L, ∀ i φ, φ ∈ Ioo (0:ℝ) (2*π/k) →
      ‖u.d t (theta x e i φ t) + Complex.I*u.G t (theta x e i φ t)‖ < ε) :
    (u.adjusted (boundaries x e)).End L c := by
  refine ⟨hg,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  have he := half_pos hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hg _ he,hd _ he] with t ht ht' w hw
  let y := 2*π*w
  have hy : y ∈ Icc 0 (2*π) := ⟨mul_nonneg turn_pos.le hw.1,
    mul_le_of_le_one_right turn_pos.le hw.2⟩
  have ha : dist (-Complex.I*(c*phaseFactor (-1) y)) (-Complex.I*u.G t y) < ε/2 := by
    have h := ht w hw
    rw [dist_eq_norm] at h
    rw [dist_eq_norm,← mul_sub,norm_mul,norm_neg,Complex.norm_I,one_mul]
    exact h
  have hb : dist (-Complex.I*u.G t y) (u.representative (boundaries x e) t y) < ε/2 := by
    by_cases hn : y ∈ (boundaries x e).points t
    · rw [u.on_seam _ hn,dist_self]
      exact he
    rw [u.off_seam _ hn,dist_comm,dist_eq_norm,neg_mul,sub_neg_eq_add]
    obtain ⟨i,φ,hφ,he⟩ := open_sector x e t hy hn
    simpa only [he] using ht' i φ hφ
  have h := add_lt_add ha hb
  rw [add_halves] at h
  exact lt_of_le_of_lt (dist_triangle _ _ _) h

end
end HeunSpectralTrees.Finite.High
