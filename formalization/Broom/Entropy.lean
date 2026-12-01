import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set MeasureTheory Real
noncomputable section
namespace Broom

private def P (d : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, d ^ u
private def arg (m d u : ℝ) : ℝ := (1 - d) * u + m
private def qfun (m d u : ℝ) : ℝ := 1 + Real.log (arg m d u)
private def Q (m d : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, qfun m d u

set_option autoImplicit false

private theorem pow_cont {d : ℝ} (hd : 0 < d) : Continuous (fun u : ℝ => d ^ u) :=
  continuous_const.rpow continuous_id (fun _ => Or.inl hd.ne')

private theorem arg_ge_one {m d u : ℝ} (hd : d ∈ Icc 2 m) (hu : u ∈ Icc 0 1) :
    1 ≤ arg m d u := by
  have h := mul_nonneg (show 0 ≤ d - 1 by linarith [hd.1]) (sub_nonneg.mpr hu.2)
  unfold arg
  linarith [hd.2]

private theorem q_cont {m d : ℝ} (hd : d ∈ Icc 2 m) :
    ContinuousOn (qfun m d) (Icc 0 1) := by
  refine continuousOn_const.add ?_
  exact (by unfold arg; fun_prop : Continuous (arg m d)).continuousOn.log (fun u hu => by
    have := arg_ge_one hd hu
    linarith)

private theorem q_ge_one {m d u : ℝ} (hd : d ∈ Icc 2 m) (hu : u ∈ Icc 0 1) :
    1 ≤ qfun m d u := by
  unfold qfun
  linarith [Real.log_nonneg (arg_ge_one hd hu)]

private theorem p_eq {d : ℝ} (hd : 1 < d) : P d = (d - 1) / Real.log d := by
  have hd0 : 0 < d := by linarith
  have hl : Real.log d ≠ 0 := (Real.log_pos hd).ne'
  have h : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => d ^ s / Real.log d) (d ^ u) u := by
    intro u _
    convert ((Real.hasStrictDerivAt_const_rpow hd0 u).hasDerivAt.div_const (Real.log d)) using 1
    field_simp
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt h ((pow_cont hd0).intervalIntegrable 0 1)
  simpa [P, sub_div] using hi

private theorem q_eq {m d : ℝ} (hd : d ∈ Icc 2 m) :
    Q m d = (m * Real.log m - (m-d+1) * Real.log (m-d+1)) / (d-1) := by
  have hn : 1-d ≠ 0 := by linarith [hd.1]
  have hn' : d-1 ≠ 0 := by linarith [hd.1]
  let F := fun u : ℝ => arg m d u * Real.log (arg m d u) / (1 - d)
  have h : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt F (qfun m d u) u := by
    intro u hu
    rw [uIcc_of_le (by norm_num)] at hu
    have h0 : arg m d u ≠ 0 := by linarith [arg_ge_one hd hu]
    have ha : HasDerivAt (arg m d) (1 - d) u := by
      change HasDerivAt (fun t : ℝ => (1-d)*t + m) (1-d) u
      simpa only [id_eq, mul_one] using (((hasDerivAt_id u).const_mul (1 - d)).add_const m)
    convert (((Real.hasDerivAt_mul_log h0).comp u ha).div_const (1 - d)) using 1
    unfold qfun
    field_simp
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((q_cont hd).intervalIntegrable_of_Icc (by norm_num))
  change (∫ u in (0 : ℝ)..1, qfun m d u) = _
  rw [hi]
  dsimp [F, arg]
  simp only [mul_one, mul_zero, zero_add]
  rw [show 1-d+m = m-d+1 by ring]
  field_simp [hn, hn']
  ring

private theorem q_pos {m d : ℝ} (hd : d ∈ Icc 2 m) : 0 < Q m d := by
  have h := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) (by norm_num)
    (show IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 from intervalIntegrable_const)
    ((q_cont hd).intervalIntegrable_of_Icc (by norm_num))
    (fun u hu => q_ge_one hd hu)
  change 0 < ∫ u in (0 : ℝ)..1, qfun m d u
  linarith [show (∫ _ in (0 : ℝ)..1, (1 : ℝ)) = 1 by simp]

private theorem p_pos {d : ℝ} (hd : 1 < d) : 0 < P d := by
  rw [p_eq hd]
  exact div_pos (by linarith) (Real.log_pos hd)

private theorem p_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : P x ≤ P y := by
  exact intervalIntegral.integral_mono_on (by norm_num) ((pow_cont hx).intervalIntegrable 0 1)
    ((pow_cont (lt_of_lt_of_le hx hxy)).intervalIntegrable 0 1)
    (fun u hu => Real.rpow_le_rpow hx.le hxy hu.1)

private theorem q_anti {m x y : ℝ} (hx : x ∈ Icc 2 m) (hy : y ∈ Icc 2 m) (hxy : x ≤ y) :
    Q m y ≤ Q m x := by
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((q_cont hy).intervalIntegrable_of_Icc (by norm_num))
    ((q_cont hx).intervalIntegrable_of_Icc (by norm_num))
  intro u hu
  apply add_le_add_left
  apply Real.log_le_log (by linarith [arg_ge_one hy hu])
  unfold arg
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) hu.1]

private theorem p_strictConcave : StrictConcaveOn ℝ (Ioi 0) P := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  simp only [mem_Ioi] at hx hy
  simp only [smul_eq_mul]
  let z := a*x+b*y
  have hz : 0 < z := by dsimp [z]; positivity
  change a * (∫ u in (0 : ℝ)..1, x ^ u) + b * (∫ u in (0 : ℝ)..1, y ^ u)
    < ∫ u in (0 : ℝ)..1, z ^ u
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((continuous_const.mul (pow_cont hx)).intervalIntegrable 0 1)
         ((continuous_const.mul (pow_cont hy)).intervalIntegrable 0 1)]
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
    (((continuous_const.mul (pow_cont hx)).add (continuous_const.mul (pow_cont hy))).continuousOn)
    (pow_cont hz).continuousOn
  · intro u hu
    exact (Real.concaveOn_rpow hu.1.le hu.2).2 hx.le hy.le ha.le hb.le hab
  · refine ⟨1/2, ⟨by norm_num, by norm_num⟩, ?_⟩
    exact (Real.strictConcaveOn_rpow (p := (1/2 : ℝ)) (by norm_num) (by norm_num)).2
      hx.le hy.le hxy ha hb hab

private theorem q_concave (m : ℝ) : ConcaveOn ℝ (Icc 2 m) (Q m) := by
  refine ⟨convex_Icc 2 m, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  let z := a*x+b*y
  have hz : z ∈ Icc 2 m := (convex_Icc (2 : ℝ) m) hx hy ha hb hab
  change a * (∫ u in (0 : ℝ)..1, qfun m x u) + b * (∫ u in (0 : ℝ)..1, qfun m y u)
    ≤ ∫ u in (0 : ℝ)..1, qfun m z u
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add
        ((continuousOn_const.mul (q_cont hx)).intervalIntegrable_of_Icc (by norm_num))
        ((continuousOn_const.mul (q_cont hy)).intervalIntegrable_of_Icc (by norm_num))]
  apply intervalIntegral.integral_mono_on (by norm_num)
    (((continuousOn_const.mul (q_cont hx)).add (continuousOn_const.mul (q_cont hy))).intervalIntegrable_of_Icc (by norm_num))
    ((q_cont hz).intervalIntegrable_of_Icc (by norm_num))
  intro u hu
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2
    (show arg m x u ∈ Ioi 0 from lt_of_lt_of_le zero_lt_one (arg_ge_one hx hu))
    (show arg m y u ∈ Ioi 0 from lt_of_lt_of_le zero_lt_one (arg_ge_one hy hu))
    ha hb hab
  simp only [smul_eq_mul] at hlog
  have harg : a * arg m x u + b * arg m y u = arg m z u := by
    unfold arg z
    linear_combination (u + m) * hab
  rw [harg] at hlog
  unfold qfun
  linarith only [hlog, hab]

/-- Strict concavity of the compressed-root entropy cost on the real degree interval. -/
theorem strictConcave_rootTerm (m : ℝ) : StrictConcaveOn ℝ (Icc 2 m)
    (fun d => (m * Real.log m - (m-d+1) * Real.log (m-d+1)) / Real.log d) := by
  refine ⟨convex_Icc 2 m, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  let z := a*x+b*y
  have hz : z ∈ Icc 2 m := (convex_Icc (2 : ℝ) m) hx hy ha.le hb.le hab
  have hform (d : ℝ) (hd : d ∈ Icc 2 m) :
      (m * Real.log m - (m-d+1) * Real.log (m-d+1)) / Real.log d = P d * Q m d := by
    have hd1 : 1 < d := by linarith [hd.1]
    rw [p_eq hd1, q_eq hd]
    field_simp [(Real.log_pos hd1).ne', (sub_pos.mpr hd1).ne']
    ring
  change a * _ + b * _ < (m * Real.log m - (m-z+1) * Real.log (m-z+1)) / Real.log z
  dsimp only
  rw [hform x hx, hform y hy, hform z hz]
  have hpx : 0 < P x := p_pos (by linarith [hx.1])
  have hpy : 0 < P y := p_pos (by linarith [hy.1])
  have hp : a * P x + b * P y < P z := p_strictConcave.2
    (show x ∈ Ioi 0 from lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hx.1)
    (show y ∈ Ioi 0 from lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hy.1) hxy ha hb hab
  have hq : a * Q m x + b * Q m y ≤ Q m z := (q_concave m).2 hx hy ha.le hb.le hab
  have hprod : 0 ≤ (P x - P y) * (Q m y - Q m x) := by
    rcases le_total x y with h | h
    · apply mul_nonneg_of_nonpos_of_nonpos
      · exact sub_nonpos.mpr (p_mono (by linarith [hx.1]) h)
      · exact sub_nonpos.mpr (q_anti hx hy h)
    · exact mul_nonneg (sub_nonneg.mpr (p_mono (by linarith [hy.1]) h))
          (sub_nonneg.mpr (q_anti hy hx h))
  calc
    a*(P x*Q m x) + b*(P y*Q m y)
        ≤ (a*P x+b*P y)*(a*Q m x+b*Q m y) := by
            have h := mul_nonneg (mul_nonneg ha.le hb.le) hprod
            calc
              _ = (a*P x*Q m x + b*P y*Q m y)*(a+b) := by rw [hab]; ring
              _ ≤ _ := by nlinarith only [h]
    _ ≤ (a*P x+b*P y)*Q m z := mul_le_mul_of_nonneg_left hq (by positivity)
    _ < P z * Q m z := mul_lt_mul_of_pos_right hp (q_pos hz)

/-- An adjacent strict inequality in the variable root degree. -/
theorem rootTerm_midpoint {m d : ℝ} (hlo : 2 ≤ d-1) (hhi : d+1 ≤ m) :
    (m * Real.log m - (m-(d-1)+1) * Real.log (m-(d-1)+1)) / Real.log (d-1) +
    (m * Real.log m - (m-(d+1)+1) * Real.log (m-(d+1)+1)) / Real.log (d+1) <
    2 * ((m * Real.log m - (m-d+1) * Real.log (m-d+1)) / Real.log d) := by
  have h := (strictConcave_rootTerm m).slope_anti_adjacent (x := d-1) (y := d) (z := d+1)
    ⟨hlo, by linarith⟩ ⟨by linarith, hhi⟩ (by linarith) (by linarith)
  simp only [show d + 1 - d = 1 by ring, show d - (d-1) = 1 by ring, div_one] at h
  linarith

/-- An interior degree has strictly larger compressed-root cost than the lesser endpoint. -/
theorem rootTerm_gt_min_endpoints {m d : ℝ} (hd : 2 < d) (hm : d < m) :
    let H := fun z : ℝ => (m*Real.log m - (m-z+1)*Real.log (m-z+1)) / Real.log z
    min (H 2) (H m) < H d := by
  dsimp only
  let H := fun z : ℝ => (m*Real.log m - (m-z+1)*Real.log (m-z+1)) / Real.log z
  change min (H 2) (H m) < H d
  let a := (m-d)/(m-2)
  let b := (d-2)/(m-2)
  have hm2 : 0 < m-2 := by linarith
  have ha : 0 < a := div_pos (sub_pos.mpr hm) hm2
  have hb : 0 < b := div_pos (sub_pos.mpr hd) hm2
  have hab : a+b=1 := by dsimp [a,b]; field_simp [hm2.ne']
  have hcomb : a*2+b*m=d := by dsimp [a,b]; field_simp [hm2.ne']; ring
  have ht := (strictConcave_rootTerm m).2 (x := 2) (y := m)
    ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith) ha hb hab
  change a*H 2+b*H m < H (a*2+b*m) at ht
  rw [hcomb] at ht
  apply lt_of_le_of_lt _ ht
  calc
    min (H 2) (H m) = (a+b)*min (H 2) (H m) := by rw [hab, one_mul]
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le)

/-- Strict concavity of the entropy increment after removing one leaf. -/
theorem strictConcave_entropyDiff :
    StrictConcaveOn ℝ (Ioi 1) (fun x : ℝ => x * Real.log x - (x-1)*Real.log (x-1)) := by
  let f := fun x : ℝ => x * Real.log x - (x-1)*Real.log (x-1)
  have hder {x : ℝ} (hx : 1 < x) : HasDerivAt f (Real.log (x/(x-1))) x := by
    have h1 : x ≠ 0 := by linarith
    have h2 : x-1 ≠ 0 := by linarith
    have hs : HasDerivAt (fun y : ℝ => y-1) 1 x := by
      simpa using (hasDerivAt_id x).sub_const 1
    convert (Real.hasDerivAt_mul_log h1).sub ((Real.hasDerivAt_mul_log h2).comp x hs) using 1
    rw [Real.log_div h1 h2]
    ring
  change StrictConcaveOn ℝ (Ioi 1) f
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 1)
    (fun x (hx : 1<x) => (hder hx).continuousAt.continuousWithinAt)
  intro x hx y hy hxy
  have hx' : 1 < x := interior_subset hx
  have hy' : 1 < y := interior_subset hy
  rw [(hder hx').deriv, (hder hy').deriv]
  exact Real.log_lt_log (div_pos (by linarith) (by linarith))
    ((div_lt_div_iff₀ (by linarith) (by linarith)).2 (by nlinarith))

end Broom
