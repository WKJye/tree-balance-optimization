import ExtensionGrouping

namespace Research.Grouping
open Real Finset Filter Set
noncomputable section

/-- Uniform curvature constant on the interval of feasible triple sums. -/
def curvature (m K : ℝ) := 1/(2*K*(2*K+1)*m)

private def adjust (m K x : ℝ) := penalty 1 m 3 x - curvature m K / 2 * x^2
private def adjustSlope (m K x : ℝ) :=
  (log x+1)/log 3 - (log (1+x)+1)/log m - curvature m K*x

private theorem first_adjust {m K x : ℝ} (hx : 0 < x) :
    HasDerivAt (adjust m K) (adjustSlope m K x) x := by
  have ha := (hasDerivAt_mul_log (by linarith : 1+x ≠ 0)).comp x ((hasDerivAt_id x).const_add 1)
  have hb := ((hasDerivAt_mul_log hx.ne').div_const (log 3)).sub (ha.div_const (log m))
  convert hb.sub (((hasDerivAt_pow 2 x).const_mul (curvature m K / 2))) using 1
  simp [adjust, adjustSlope, penalty, ExtensionExtrema.CloneTree.h]
  ring

private theorem adjust_convex {m K : ℝ} (hm : 3 ≤ m) (hK : 0 < K) :
    StrictConvexOn ℝ (Ioo 0 (2*K)) (adjust m K) := by
  apply strictConvexOn_of_deriv2_pos' (convex_Ioo _ _)
  · exact fun x hx => (first_adjust hx.1).continuousAt.continuousWithinAt
  · intro x hx
    have hX := hx.1
    have hXL := hx.2
    have hd : deriv (adjust m K) =ᶠ[nhds x] adjustSlope m K :=
      (lt_mem_nhds hX).mono (fun y hy => (first_adjust hy).deriv)
    have ha := (((hasDerivAt_log (by linarith : 1+x ≠ 0)).comp x
      ((hasDerivAt_id x).const_add 1)).add_const 1).div_const (log m)
    have hb := (((hasDerivAt_log hX.ne').add_const 1).div_const (log 3)).sub ha
    have hder : deriv (adjustSlope m K) x =
        x⁻¹/log 3 - (1+x)⁻¹/log m - curvature m K := by
      simpa [adjustSlope] using (hb.sub ((hasDerivAt_id x).const_mul (curvature m K))).deriv
    change 0 < deriv (deriv (adjust m K)) x
    rw [hd.deriv_eq, hder]
    have hlog : 0 < log m := log_pos (by linarith)
    have h3 : 0 < log 3 := log_pos (by norm_num)
    have hm3 := log_le_log (by norm_num : (0:ℝ)<3) hm
    have hsmall : 1/(x*log m) ≤ 1/(x*log 3) :=
      one_div_le_one_div_of_le (mul_pos hX h3) (mul_le_mul_of_nonneg_left hm3 hX.le)
    have hdiff : 1/(x*log m) - 1/((1+x)*log m) = 1/(x*(1+x)*log m) := by
      field_simp [hX.ne', hlog.ne', (by linarith : 1+x ≠ 0)]
      ring
    have hg : curvature m K < 1/(x*(1+x)*log m) := by
      apply one_div_lt_one_div_of_lt (by positivity)
      have hp : x*(1+x) < (2*K)*(2*K+1) :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_right hXL (by linarith : 0 < 1+x))
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hp hlog)
        (mul_le_mul_of_nonneg_left (Real.log_le_self (by linarith : 0 ≤ m)) (by positivity))
    rw [← one_div, ← one_div, div_div, div_div]
    linarith

/-- A Jensen gap that remains computably separated for unequal integer triple sums. -/
theorem groups_gap {m : ℕ} {K : ℝ} (hm : 3 ≤ m) (hK : 0 < K)
    (s : Fin m → ℝ) (hs : ∀ i, s i ∈ Ioo 0 (2*K)) (htot : ∑ i, s i = m*K) :
    curvature m K / 2 * (∑ i, (s i-K)^2) ≤
      (∑ i, penalty 1 m 3 (s i)) - m * penalty 1 m 3 K := by
  have hm0 : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have hw : ∑ _i : Fin m, 1/(m:ℝ) = 1 := by simp [hm0.ne', one_div]
  have hj := (adjust_convex (by exact_mod_cast hm : (3:ℝ) ≤ (m:ℝ)) hK).convexOn.map_sum_le
    (fun (i:Fin m) (_:i∈Finset.univ) => (one_div_pos.mpr hm0).le) hw (fun i _ => hs i)
  simp only [smul_eq_mul, ← mul_sum] at hj
  have havg : 1/(m:ℝ) * ∑ i, s i = K := by rw [htot]; field_simp
  rw [havg, one_div_mul_eq_div] at hj
  have hmain := (le_div_iff₀ hm0).mp hj
  simp only [adjust, sum_sub_distrib, ← mul_sum] at hmain
  have sq (i) : (s i-K)^2 = (s i)^2 - (2*K)*s i + K^2 := by ring
  simp_rw [sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, htot, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  linarith

theorem integer_spread {m K : ℕ} (s : Fin m → ℕ)
    (ht : ∑ i, s i = m*K) (unequal : ∃ i, s i ≠ K) :
    (2:ℝ) ≤ ∑ i, ((s i:ℝ)-K)^2 := by
  obtain ⟨k,hk⟩ := unequal
  have below : ∃ i, s i < K := by
    by_contra! h
    have high := Finset.sum_lt_sum (fun i (_:i ∈ Finset.univ) => h i)
      ⟨k, Finset.mem_univ k, lt_of_le_of_ne (h k) (Ne.symm hk)⟩
    simp [ht] at high
  have above : ∃ i, K < s i := by
    by_contra! h
    have low := Finset.sum_lt_sum (fun i (_:i ∈ Finset.univ) => h i)
      ⟨k, Finset.mem_univ k, lt_of_le_of_ne (h k) hk⟩
    simp [ht] at low
  obtain ⟨i,hi⟩ := below
  obtain ⟨j,hj⟩ := above
  have hij : i ≠ j := by rintro rfl; omega
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i,j} : Finset (Fin m)))
    (fun k _ _ => sq_nonneg ((s k : ℝ)-K))
  simp only [Finset.sum_pair hij] at hsum
  have hi' : (s i:ℝ)+1 ≤ K := by exact_mod_cast hi
  have hj' : (K:ℝ)+1 ≤ s j := by exact_mod_cast hj
  nlinarith [sq_nonneg ((K:ℝ) - s i - 1), sq_nonneg ((s j:ℝ) - K - 1)]

/-- E02's inverse-polynomial separation in the tree score, expressed as
curvature / denominator = 1 / (2 K (2K+1)^2 m^2). -/
theorem triple_score_gap {m K : ℕ} (hm : 3 ≤ m) (hK : 0 < K)
    (w : Fin m → Fin 3 → ℕ) (s : Fin m → ℕ) (hs : ∀ i, ∑ j, w i j = s i)
    (hr : ∀ i, 0 < s i ∧ s i < 2*K)
    (ht : ∑ i, s i = m*K) (hne : ∃ i, s i ≠ K) :
    1 / (2*(K:ℝ)*(2*K+1)^2*(m:ℝ)^2) ≤
      (group 1 1 (fun i j => (w i j : ℝ))).score -
      threshold m 3 1 K (∑ i, ∑ j, ExtensionExtrema.CloneTree.h (w i j)) := by
  have ht' : (∑ i, (s i:ℝ)) = (m:ℝ)*K := by exact_mod_cast ht
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hK' : 0 < (K:ℝ) := by exact_mod_cast hK
  have hr' (i) : (s i:ℝ) ∈ Ioo 0 (2*(K:ℝ)) := by
    constructor
    · exact_mod_cast (hr i).1
    · exact_mod_cast (hr i).2
  have hs' (i) : groupMass (fun i j => (w i j:ℝ)) i = (s i:ℝ) := by
    change ∑ j, (w i j : ℝ) = (s i : ℝ)
    exact_mod_cast hs i
  have hmain := groups_gap hm hK' (fun i => (s i:ℝ)) hr' ht'
  have hcurv : 0 < curvature m K := by unfold curvature; positivity
  have hlow := mul_le_mul_of_nonneg_left (integer_spread s ht hne) (div_nonneg hcurv.le (by norm_num : (0:ℝ) ≤ 2))
  have hgap : curvature m K ≤
      (∑ i, penalty 1 m 3 (s i)) - m*penalty 1 m 3 K := by linarith
  have hd : 0 < (m:ℝ)*1+2*(m*K) := by positivity
  have hfactor : (1 / (2*(K:ℝ)*(2*K+1)^2*(m:ℝ)^2)) * (m*1 + 2*(m*K)) = curvature m K := by
    unfold curvature
    field_simp
    ring
  rw [ExtensionExtrema.CloneTree.score, group_num, group_den]
  simp_rw [hs', ht']
  unfold threshold
  rw [← sub_div, le_div_iff₀ hd, hfactor]
  linarith


end
end Research.Grouping
