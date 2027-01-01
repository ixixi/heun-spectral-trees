module

public import HeunSpectralTrees.Finite.HighSubarc
public import HeunSpectralTrees.Finite.HighBand

@[expose] public section

/-! # Integration by parts on a sector with affine angular velocity -/

namespace HeunSpectralTrees.Finite.High.Transported

open Real MeasureTheory Set Filter Topology

noncomputable section

variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)} {v : Trace x j l} (u : Transported v)

def edgePrimitive (t a h w : ℝ) :=
  ((h:ℂ)*((w:ℂ)-a)-Complex.I/(2*π))*u.turnValue t w

theorem edge_deriv (t a h w : ℝ)
    (hd : HasDerivAt (u.G t) (u.d t (2*π*w)) (2*π*w))
    (hv : v.v t (2*π*w) = h*(2*π*(w-a))) :
    HasDerivAt (u.edgePrimitive t a h)
      (u.turnRate t w+((h:ℂ)-1)*u.turnValue t w) w := by
  have h₁ : HasDerivAt (fun y : ℝ => 2*π*y) (2*π) w := by
    simpa using (hasDerivAt_id' w).const_mul (2*π)
  have h₂ := hd.scomp w h₁
  have h₃ := (((hasDerivAt_id' w).ofReal_comp.sub_const (a:ℂ)).const_mul
    (h:ℂ)).sub_const (Complex.I/(2*(π:ℂ)))
  convert h₃.fun_mul h₂ using 1
  · rfl
  · unfold turnRate evolve turnValue
    rw [hv]
    simp only [Function.comp_apply,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_ofNat,
      Complex.ofReal_one]
    have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
    field_simp
    ring

theorem rate_int_on (t : ℝ) {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (u.turnRate t) volume a b :=
  (u.time_int t).mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ha hb)

theorem sector_parts (t a b h : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hv : ∀ w ∈ uIcc a b, v.v t (2*π*w) = h*(2*π*(w-a))) :
    (∫ w in a..b, u.turnRate t w)+((h:ℂ)-1)*(∫ w in a..b, u.turnValue t w) =
      u.edgePrimitive t a h b-u.edgePrimitive t a h a := by
  let R := fun w => u.turnRate t w+((h:ℂ)-1)*u.turnValue t w
  have hR : IntervalIntegrable R volume a b :=
    (u.rate_int_on t ha hb).add (((u.turn_cont t).intervalIntegrable ..).const_mul _)
  have hp : Continuous (u.edgePrimitive t a h) := by
    have := u.turn_cont t
    unfold edgePrimitive
    fun_prop
  obtain ⟨s,hs⟩ := u.pieces t
  let d := s.image (fun θ => θ/(2*π))
  have had (w : ℝ) (hw : w ∈ Ioo 0 1) (hx : w ∈ uIcc a b) (hn : w ∉ d) :
      HasDerivAt (u.edgePrimitive t a h) (R w) w := by
    have hπ : 0 < 2*π := by positivity
    apply u.edge_deriv t a h w _ (hv w hx)
    apply hs _ ⟨mul_pos hπ hw.1,mul_lt_of_lt_one_right hπ hw.2⟩
    intro hθ
    exact hn (Finset.mem_image.mpr ⟨_,hθ,mul_div_cancel_left₀ _ hπ.ne'⟩)
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add
    (u.rate_int_on t ha hb) (((u.turn_cont t).intervalIntegrable ..).const_mul _)]
  rcases le_total a b with hab|hab
  · apply Spatial.Circle.fundamental hab d hp hR
    intro w hw hn
    exact had w ⟨ha.1.trans_lt hw.1,hw.2.trans_le hb.2⟩
      (by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hw) hn
  · rw [intervalIntegral.integral_symm b a,neg_eq_iff_eq_neg,neg_sub]
    apply Spatial.Circle.fundamental hab d hp hR.symm
    intro w hw hn
    exact had w ⟨hb.1.trans_lt hw.1,hw.2.trans_le ha.2⟩
      (by rw [uIcc_of_ge hab]; exact Ioo_subset_Icc_self hw) hn

end
end HeunSpectralTrees.Finite.High.Transported
