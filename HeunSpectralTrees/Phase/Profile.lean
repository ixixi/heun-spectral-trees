module

public import HeunSpectralTrees.Phase.Choose
public import HeunSpectralTrees.Phase.ActualMass
public import HeunSpectralTrees.Phase.Unrestricted
public import HeunSpectralTrees.Phase.Inhomogeneous

@[expose] public section

/-! Both moving-interval bounds for an actual pair of distinct sectors and arbitrary
masses obtained by scaling their weights by numbers in the unit interval. -/

namespace HeunSpectralTrees.Phase
open HeunSpectralTrees.Finite.High

noncomputable section

variable {k : ℕ} (x : Sectors k) (j l : Fin (k+1)) (t : ℝ)

theorem width_half (hp : 4 ≤ (k:ℝ)*x.p t) : width x j t+width x l t ≤ 1/2 := by
  have hk := mul_pos x.hkR (x.hp t)
  rw [width,width,← add_div,div_le_iff₀ hk]
  linarith only [hp,x.u_lt_one j t,x.u_lt_one l t]

theorem ratio_range {w : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1) :
    x.weightedTail j w t/x.mass.R t ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨hl,hu⟩ := x.weighted_bounds j hw.1 hw.2 t
  exact ⟨div_nonneg hl (x.mass.hR t).le,(div_le_one (x.mass.hR t)).mpr hu⟩

theorem profile_pair (hjl : j ≠ l) (i : Fin 6) (hi : (constants i).HasOrder k)
    {w z X Y Z : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (ht : Slabs (width x j t) (width x l t) X Y Z) :
    pair (width x j t) (width x l t) X Y Z
      (x.weightedTail j w t/x.mass.R t) (x.weightedTail l z t/x.mass.R t) ≤
      ((x.mass.profile t).datum i hi).U := by
  have hj := width_pos x j t
  have hl := width_pos x l t
  have hs := width_pair x j hjl t
  have hr := ratio_range x j t hw
  have hr' := ratio_range x l t hz
  refine choose_bound _ _ hi (pair_free hj hl hs ht hr hr') ?_
  intro m K U half ok hm hmk hK hp h₀
  refine Cells.actual_bound ok hm hmk hK hj hl ?_ ht hr.1 hr'.1
    (weighted_cap x j hw.2 t hp) (weighted_cap x l hz.2 t hp)
  cases half
  · exact hs
  · exact width_half x j l t (h₀ rfl)

theorem profile_U (hjl : j ≠ l) (i : Fin 6) (hi : (constants i).HasOrder k)
    {w z : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    {v : ℝ → ℝ} (ht : Transport v (x.b t) (x.p t-x.b t))
    (ha : LinearArc v (2*Real.pi*width x j t)) (hb : LinearArc v (2*Real.pi*(-width x l t))) :
    let s := x.mass.profile t
    ‖(x.weightedTail j w t:ℂ)*drift v (width x j t) -
      (x.weightedTail l z t:ℂ)*drift v (-width x l t)‖ ≤
      s.R*Real.pi*s.p*s.u*(1-s.u)*(s.datum i hi).U := by
  let s := x.mass.profile t
  have hu : s.u < 1 := (div_lt_one s.hp).mpr (sub_lt_self _ s.hb)
  have hC := mul_pos (mul_pos Real.pi_pos (sub_pos.mpr s.hbp)) (sub_pos.mpr hu)
  have e : s.p*s.u = s.p-s.b := mul_div_cancel₀ _ s.hp.ne'
  have hd := transport_endpoints ht s.hb s.hbp (width_pos x j t) (width_pos x l t)
    (width_pair x j hjl t) ha hb
  dsimp only
  rw [drift_eq s.hR hC ha hb]
  refine (mul_le_mul_of_nonneg_left (profile_pair x j l t hjl i hi hw hz hd)
    (mul_pos s.hR hC).le).trans ?_
  change s.R*(Real.pi*(s.p-s.b)*(1-s.u))*(s.datum i hi).U ≤ _
  rw [← e]
  exact le_of_eq (by dsimp only [s]; ring)

theorem actual_V (i : Fin 6) (hi : (constants i).HasOrder k)
    {w z : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    let s := x.mass.profile t
    ‖(x.weightedTail j w t:ℂ)*angularMean (width x j t) (fun θ => Complex.exp (-Complex.I*θ)) -
      (x.weightedTail l z t:ℂ)*angularMean (-width x l t) (fun θ => Complex.exp (-Complex.I*θ))‖ ≤
      s.R*(s.datum i hi).V := by
  exact profile_V (x.mass.profile t) i hi
    (x.weighted_bounds j hw.1 hw.2 t) (x.weighted_bounds l hz.1 hz.2 t)
    ⟨(x.u_pos j t).le,(x.u_lt_one j t).le⟩ ⟨(x.u_pos l t).le,(x.u_lt_one l t).le⟩

end
end HeunSpectralTrees.Phase
