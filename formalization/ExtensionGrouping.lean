import ExtensionExtrema
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen

/-! E02. On a fixed two-level topology the nonlinear part of the objective
is a strictly convex function of group masses. This gives the exact attaining
condition used in the reduction from 3-PARTITION. -/

namespace Research.Grouping
open ExtensionExtrema CloneTree Finset Real Set Filter
noncomputable section

def group (root own : ℝ) {m q : ℕ} (weights : Fin m → Fin q → ℝ) : CloneTree :=
  .node root m (fun i => .node own q (fun j => .node (weights i j) 0 Fin.elim0))

def penalty (c m q x : ℝ) := h x / log q - h (c+x) / log m

def groupMass {m q : ℕ} (w : Fin m → Fin q → ℝ) (i : Fin m) := ∑ j, w i j

theorem group_den (root c : ℝ) {m q : ℕ} (w : Fin m → Fin q → ℝ) :
    (group root c w).den = m*c + 2*∑ i, groupMass w i := by
  simp [group, groupMass, den, mass, Finset.sum_add_distrib]
  ring

theorem group_num (root c : ℝ) {m q : ℕ} (w : Fin m → Fin q → ℝ) :
    (group root c w).num = h (m*c + ∑ i, groupMass w i)/log m -
      (∑ i, ∑ j, h (w i j))/log q + ∑ i, penalty c m q (groupMass w i) := by
  simp only [group, num, mass, groupMass, penalty, Finset.univ_eq_empty,
    Finset.sum_empty, Nat.cast_zero, log_zero, div_zero, sum_const_zero, add_zero,
    sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sub_div,
    sum_sub_distrib, ← sum_div]
  ring

private def slope (c m q x : ℝ) := (log x+1)/log q - (log (c+x)+1)/log m

private theorem cost_deriv {c m q x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    HasDerivAt (penalty c m q) (slope c m q x) x := by
  have hd := (hasDerivAt_mul_log (ne_of_gt (add_pos hc hx))).comp x ((hasDerivAt_id x).const_add c)
  simpa [penalty, slope, h] using
    ((hasDerivAt_mul_log hx.ne').div_const (log q)).sub (hd.div_const (log m))

theorem penalty_strictConvex {c m q : ℝ} (hc : 0 < c) (hq : 1 < q) (hm : q ≤ m) :
    StrictConvexOn ℝ (Ioi 0) (penalty c m q) := by
  apply strictConvexOn_of_deriv2_pos' (convex_Ioi _)
  · exact fun x hx => (cost_deriv hc hx).continuousAt.continuousWithinAt
  · intro x hx
    change 0 < x at hx
    have hs : deriv (penalty c m q) =ᶠ[nhds x] slope c m q :=
      (lt_mem_nhds hx).mono (fun y hy => (cost_deriv hc hy).deriv)
    have hd := (((hasDerivAt_log hx.ne').add_const 1).div_const (log q)).sub
      ((((hasDerivAt_log (add_pos hc hx).ne').comp x ((hasDerivAt_id x).const_add c)).add_const 1).div_const (log m))
    change 0 < deriv (deriv (penalty c m q)) x
    rw [hs.deriv_eq]
    have hcalc : deriv (slope c m q) x = x⁻¹/log q - (c+x)⁻¹/log m := by
      simpa [slope] using hd.deriv
    rw [hcalc, sub_pos, ← one_div, ← one_div, div_div, div_div]
    apply one_div_lt_one_div_of_lt (mul_pos hx (log_pos hq))
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith : x < c+x) (log_pos hq))
      (mul_le_mul_of_nonneg_left (log_le_log (lt_trans zero_lt_one hq) hm) (add_pos hc hx).le)

/-- Equality case for the analytic threshold with exactly m groups. -/
theorem groups_equal_iff {c : ℝ} {m q : ℕ} (hc : 0 < c) (hq : 2 ≤ q) (hm : q ≤ m)
    (s : Fin m → ℝ) (hs : ∀ i, 0 < s i) (K : ℝ) (hK : ∑ i, s i = m*K) :
    (∑ i, penalty c m q (s i)) = m * penalty c m q K ↔ ∀ i, s i = K := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hsum : ∑ _i : Fin m, 1/(m:ℝ) = 1 := by
    simp [hm0.ne', one_div]
  have hmean : ∑ i, (1/(m:ℝ)) • s i = K := by
    simp [smul_eq_mul, ← mul_sum, hK, hm0.ne']
  have hj := (penalty_strictConvex hc (by exact_mod_cast (show 1 < q by omega) : 1 < (q:ℝ))
    (by exact_mod_cast hm : (q:ℝ) ≤ (m:ℝ))).map_sum_eq_iff
    (fun (i:Fin m) (_:i∈Finset.univ) => one_div_pos.mpr hm0) hsum (fun i _ => hs i)
  simp only [hmean, smul_eq_mul, Finset.mem_univ, forall_const, ← mul_sum] at hj
  have havg : 1/(m:ℝ) * ∑ i, s i = K := by rw [hK]; field_simp
  rw [havg] at hj
  constructor
  · intro he
    apply hj.mp
    rw [he]
    field_simp
  · intro he
    simp [he]

theorem groups_lower {c : ℝ} {m q : ℕ} (hc : 0 < c) (hq : 2 ≤ q) (hm : q ≤ m)
    (s : Fin m → ℝ) (hs : ∀ i, 0 < s i) (K : ℝ) (hK : ∑ i, s i = m*K) :
    m * penalty c m q K ≤ ∑ i, penalty c m q (s i) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hsum : ∑ _i : Fin m, 1/(m:ℝ) = 1 := by simp [hm0.ne', one_div]
  have hj := (penalty_strictConvex hc (by exact_mod_cast (show 1 < q by omega) : 1 < (q:ℝ))
    (by exact_mod_cast hm : (q:ℝ) ≤ (m:ℝ))).convexOn.map_sum_le
    (fun (i:Fin m) (_:i∈Finset.univ) => (one_div_pos.mpr hm0).le) hsum (fun i _ => hs i)
  simp only [smul_eq_mul, ← mul_sum] at hj
  have havg : 1/(m:ℝ) * ∑ i, s i = K := by rw [hK]; field_simp
  rw [havg, one_div_mul_eq_div] at hj
  have hl := (le_div_iff₀ hm0).mp hj
  linarith

/-- Analytic grouping threshold. totalPotential is the sum of x log x over
all input leaves, which is invariant under reassignment. -/
def threshold (m q : ℕ) (c K totalPotential : ℝ) :=
  (h (m*c + m*K) / log m - totalPotential/log q + m*penalty c m q K) /
  (m*c + 2*(m*K))

theorem grouping_threshold {c : ℝ} {m q : ℕ} (hc : 0 < c) (hq : 2 ≤ q) (hm : q ≤ m)
    (root : ℝ) (w : Fin m → Fin q → ℝ) (hw : ∀ i, 0 < groupMass w i)
    {K : ℝ} (hK : ∑ i, groupMass w i = m*K) :
    let bound := threshold m q c K (∑ i, ∑ j, h (w i j))
    bound ≤ (group root c w).score ∧
      ((group root c w).score = bound ↔ ∀ i, groupMass w i = K) := by
  dsimp only
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hd : 0 < (m:ℝ)*c + 2*(m*K) := by
    rw [← hK]
    exact add_pos_of_pos_of_nonneg (mul_pos hm0 hc) (by
      exact mul_nonneg (by norm_num) (sum_nonneg (fun i _ => (hw i).le)))
  have low := groups_lower hc hq hm (groupMass w) hw K hK
  have eqv := groups_equal_iff hc hq hm (groupMass w) hw K hK
  rw [score, group_num, group_den, hK]
  unfold threshold
  constructor
  · exact (div_le_div_iff_of_pos_right hd).mpr (by linarith)
  · constructor
    · intro he
      apply eqv.mp
      have h₁ := (div_le_div_iff_of_pos_right hd).mp he.le
      linarith
    · intro he
      rw [eqv.mpr he]

/-- Permuting the fixed multiset of leaves in m triples realizes the common
lower bound exactly for those permutations that solve the input 3-PARTITION
instance. The threshold is computed from the unpermuted input. -/
theorem triple_partition_reduction {m K : ℕ} (hm : 3 ≤ m)
    (a : Fin m × Fin 3 → ℕ) (ha : ∀ i, 0 < a i) (htot : ∑ i, a i = m*K) :
    (∃ σ : Equiv.Perm (Fin m × Fin 3),
      (group 1 1 (fun i j => (a (σ (i,j)) : ℝ))).score =
        threshold m 3 1 K (∑ i, h (a i))) ↔
    ∃ σ : Equiv.Perm (Fin m × Fin 3), ∀ i, ∑ j : Fin 3, a (σ (i,j)) = K := by
  have total (σ : Equiv.Perm (Fin m × Fin 3)) (f : Fin m × Fin 3 → ℝ) :
      ∑ i, ∑ j, f (σ (i,j)) = ∑ x, f x := by
    exact (Fintype.sum_prod_type (fun x => f (σ x))).symm.trans (Equiv.sum_comp σ f)
  apply exists_congr
  intro σ
  let w := fun (i : Fin m) (j : Fin 3) => (a (σ (i,j)) : ℝ)
  have hw (i) : 0 < groupMass w i := sum_pos (fun j _ => by dsimp [w]; exact_mod_cast ha (σ (i,j))) univ_nonempty
  have he : ∑ i, groupMass w i = (m:ℝ)*K := by
    unfold groupMass w
    rw [total σ (fun i => (a i : ℝ))]
    exact_mod_cast htot
  have hpot := total σ (fun i => h (a i : ℝ))
  have main := (grouping_threshold (by norm_num : (0:ℝ)<1) (by decide : 2≤3) hm 1 w hw he).2
  change (∑ i, ∑ j, h (w i j)) = _ at hpot
  rw [hpot] at main
  rw [main]
  exact forall_congr' (fun i => by unfold groupMass w; exact_mod_cast Iff.rfl)


end
end Research.Grouping
