import ExtensionMatching
import Mathlib.Analysis.Convex.Deriv

/-! Integer separation below full score for arbitrary positive clonal trees. -/

namespace Research.Matching.FullScoreGap
open ExtensionExtrema CloneTree Real Finset Filter Set
open private Research.Matching.entropy_max from ExtensionMatching
noncomputable section

private def adjusted (S x : ℝ) := h x - (1/(2*S))*x^2
private def slope (S x : ℝ) := log x+1-x/S

private theorem adjusted_deriv {S x : ℝ} (hx : 0 < x) :
    HasDerivAt (adjusted S) (slope S x) x := by
  convert (hasDerivAt_mul_log hx.ne').sub ((hasDerivAt_pow 2 x).const_mul (1/(2*S))) using 1
  simp [slope, div_eq_mul_inv]
  ring

private theorem adjusted_convex {S : ℝ} : StrictConvexOn ℝ (Ioo 0 S) (adjusted S) := by
  apply strictConvexOn_of_deriv2_pos' (convex_Ioo _ _)
  · exact fun x hx => (adjusted_deriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    have hd : deriv (adjusted S) =ᶠ[nhds x] slope S :=
      (lt_mem_nhds hx.1).mono fun y hy => (adjusted_deriv hy).deriv
    change 0 < deriv (deriv (adjusted S)) x
    have hdiff := (((hasDerivAt_log hx.1.ne').add_const 1).sub ((hasDerivAt_id x).div_const S)).deriv
    rw [hd.deriv_eq]
    change 0 < deriv (fun y => log y + 1 - y/S) x
    simp only [id_eq] at hdiff
    rw [hdiff]
    simpa [one_div] using sub_pos.mpr (one_div_lt_one_div_of_lt hx.1 hx.2)

private theorem entropy_variance {d : ℕ} (hd : 2 ≤ d) (x : Fin d → ℝ) (hx : ∀ i, 0 < x i) :
    let S := ∑ i, x i
    let a := S/d
    1/(2*S)*(∑ i, (x i-a)^2) ≤ (∑ i, h (x i)) - h S + S*log d := by
  let S := ∑ i, x i
  let a := S/d
  haveI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hS : 0 < S := sum_pos (fun i _ => hx i) univ_nonempty
  have ha : 0 < a := div_pos hS hd'
  have hs : S = d*a := by dsimp [a]; field_simp
  have hbound (i : Fin d) : x i ∈ Ioo 0 S := by
    obtain ⟨j,hj⟩ := exists_ne i
    exact ⟨hx i, single_lt_sum hj (mem_univ i) (mem_univ j) (hx j) (fun k _ _ => (hx k).le)⟩
  have hw : ∑ _i : Fin d, 1/(d:ℝ) = 1 := by simp [hd'.ne', one_div]
  have hj := (adjusted_convex (S:=S)).convexOn.map_sum_le
    (fun (i:Fin d) (_:i∈Finset.univ) => (one_div_pos.mpr hd').le) hw (fun i _ => hbound i)
  simp only [smul_eq_mul, ← mul_sum] at hj
  have hmean : 1/(d:ℝ)*(∑ i, x i) = a := by dsimp [a,S]; rw [one_div_mul_eq_div]
  rw [hmean, one_div_mul_eq_div, le_div_iff₀ hd'] at hj
  have hlog : d*h a = h S - S*log d := by
    rw [hs]; unfold h; rw [log_mul hd'.ne' ha.ne']; ring
  have sq (i) : (x i-a)^2 = (x i)^2 - (2*a)*x i + a^2 := by ring
  have hv : ∑ i, (x i-a)^2 = (∑ i, x i^2) - d*a^2 := by
    simp_rw [sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    change _ - 2*a*S + _ = _
    rw [hs]; ring
  change 1/(2*S)*(∑ i, (x i-a)^2) ≤ (∑ i, h (x i)) - h S + S*log d
  simp only [adjusted, sum_sub_distrib, ← mul_sum] at hj
  rw [hv]
  linarith only [hj, hlog]

private theorem spread {d : ℕ} (x : Fin d → ℕ) (a : ℝ)
    (hne : ∃ i j, x i ≠ x j) : (1:ℝ)/2 ≤ ∑ i, ((x i:ℝ)-a)^2 := by
  obtain ⟨i,j,hij⟩ := hne
  have pair (p q : Fin d) (hlt : x p < x q) : (1:ℝ)/2 ≤ ∑ i, ((x i:ℝ)-a)^2 := by
    have hpq : p ≠ q := by rintro rfl; omega
    have H := sum_le_sum_of_subset_of_nonneg (subset_univ ({p,q} : Finset (Fin d)))
      (fun k _ _ => sq_nonneg ((x k : ℝ)-a))
    rw [sum_pair hpq] at H
    have hsep : (x p:ℝ)+1 ≤ x q := by exact_mod_cast hlt
    nlinarith [sq_nonneg ((x p:ℝ) + x q - 2*a), sq_nonneg ((x q:ℝ)-x p-1)]
  rcases lt_or_gt_of_ne hij with H | H
  · exact pair _ _ H
  · exact pair _ _ H

/-- A nonuniform split of integer masses loses at least 1/(4 S log d). -/
theorem local_gap {d : ℕ} (hd : 2 ≤ d) (x : Fin d → ℕ) (hx : ∀ i, 0 < x i)
    (hne : ∃ i j, x i ≠ x j) :
    let S := ∑ i, (x i : ℝ)
    1/(4*S*log d) ≤ S - (h S - ∑ i, h (x i)) / log d := by
  let S := ∑ i, (x i : ℝ)
  haveI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  have hpos (i) : (0:ℝ) < x i := by exact_mod_cast hx i
  have hS : 0 < S := sum_pos (fun i _ => hpos i) univ_nonempty
  have hl : 0 < log d := log_pos (by exact_mod_cast (show 1 < d by omega))
  have H := entropy_variance hd (fun i => (x i:ℝ)) hpos
  have V := mul_le_mul_of_nonneg_left (spread x (S/d) hne) (by positivity : 0 ≤ 1/(2*S))
  change 1/(2*S)*(∑ i, ((x i:ℝ)-S/d)^2) ≤ (∑ i,h (x i))-h S+S*log d at H
  change 1/(4*S*log d) ≤ S - (h S - ∑ i, h (x i)) / log d
  rw [sub_div' (ne_of_gt hl), le_div_iff₀ hl]
  have hc : 1/(4*S*log d)*log d = 1/(2*S)*(1/2) := by field_simp; ring
  rw [hc]; linarith only [H,V]

/-- Every self-weight is a strictly positive integer. -/
def Integral : CloneTree → Prop
  | .node w _ c => (∃ k : ℕ, 0 < k ∧ w = k) ∧ ∀ i, Integral (c i)

def vertices : CloneTree → ℕ
  | .node _ _ c => 1 + ∑ i, vertices (c i)

private theorem one_le_vertices (t : CloneTree) : 1 ≤ vertices t := by
  cases t; simp [vertices]

private theorem integral_occupied {t : CloneTree} (H : Integral t) : occupied t := by
  induction t with
  | node w n c ih =>
    obtain ⟨⟨k,hk,rfl⟩,hc⟩ := H
    exact ⟨by exact_mod_cast hk, fun i => ih i (hc i)⟩

private theorem integral_mass {t : CloneTree} (H : Integral t) :
    ∃ k : ℕ, 0 < k ∧ t.mass = k := by
  induction t with
  | node w n c ih =>
    obtain ⟨⟨k,hk,rfl⟩,hc⟩ := H
    choose q hq he using fun i => ih i (hc i)
    refine ⟨k + ∑ i, q i, by omega, ?_⟩
    simp [CloneTree.mass, he, Nat.cast_sum]

private theorem den_bound {t : CloneTree} (ht : occupied t) :
    t.den ≤ ((vertices t:ℝ)-1)*t.mass := by
  induction t with
  | node w n c ih =>
    let K := ∑ i, vertices (c i)
    have hc (i : Fin n) : vertices (c i) ≤ K :=
      single_le_sum (fun j _ => Nat.zero_le (vertices (c j))) (mem_univ i)
    have hb (i : Fin n) : (c i).mass + (c i).den ≤ K*(c i).mass := by
      have h := ih i (ht.2 i)
      have hm := mass_ge_one (ht.2 i)
      have h' := mul_le_mul_of_nonneg_right (show (vertices (c i):ℝ) ≤ K by exact_mod_cast hc i)
        (zero_le_one.trans hm)
      linarith
    have sumBound := sum_le_sum (fun i (_ : i ∈ Finset.univ) => hb i)
    rw [sum_add_distrib, ← mul_sum] at sumBound
    have hw := ht.1
    change (∑ i, (c i).mass) + ∑ i, (c i).den ≤ ((↑(1+K):ℝ)-1)*(w+∑ i,(c i).mass)
    push_cast
    nlinarith [mul_nonneg (by positivity : 0 ≤ (K:ℝ)) (zero_le_one.trans hw)]

private theorem local_nonneg {n : ℕ} (c : Fin n → CloneTree) (ht : ∀ i, occupied (c i)) :
    0 ≤ (∑ i, (c i).mass) - localRaw c / log n := by
  rcases n with _ | n
  · simp [localRaw]
  rcases n with _ | n
  · simpa using zero_le_one.trans (mass_ge_one (ht 0))
  · exact sub_nonneg.mpr (Research.Matching.entropy_max (n:=n+1+1) (by omega) _
      (fun i => zero_lt_one.trans_le (mass_ge_one (ht i)))).1

/-- At least one imperfect vertex contributes a definite loss, regardless of
the heights and degrees of all other vertices. -/
theorem tree_deficit {t : CloneTree} (ht : Integral t) (N S : ℝ)
    (hN : (vertices t:ℝ) ≤ N) (hS : t.mass ≤ S) (hbad : ¬ Perfect t) :
    1/(4*N*S) ≤ t.den - t.num := by
  induction t with
  | node w n c ih =>
    classical
    have occ := integral_occupied ht
    have hw : 0 ≤ w := zero_le_one.trans occ.1
    have hm (i) : 1 ≤ (c i).mass := mass_ge_one (occ.2 i)
    have nonneg (i) : 0 ≤ (c i).den - (c i).num :=
      sub_nonneg.mpr (deficit_criterion (occ.2 i)).1
    have L := local_nonneg c occ.2
    have ch (i : Fin n) : vertices (c i) ≤ ∑ j, vertices (c j) :=
      single_le_sum (fun j _ => Nat.zero_le (vertices (c j))) (mem_univ i)
    have childN (i : Fin n) : (vertices (c i):ℝ) ≤ N := by
      apply le_trans _ hN
      exact_mod_cast (show vertices (c i) ≤ vertices (.node w n c) from
        (ch i).trans (Nat.le_add_left _ _))
    have childS (i : Fin n) : (c i).mass ≤ S :=
      (single_le_sum (fun j _ => zero_le_one.trans (hm j)) (mem_univ i)).trans
        ((le_add_of_nonneg_left hw).trans hS)
    have nodeN : (1:ℝ) ≤ N :=
      (show (1:ℝ) ≤ vertices (.node w n c) by exact_mod_cast one_le_vertices _).trans hN
    have nodeS := (mass_ge_one occ).trans hS
    have split : (CloneTree.node w n c).den - (CloneTree.node w n c).num =
        ((∑ i, (c i).mass)-localRaw c / log n) + ∑ i, ((c i).den-(c i).num) := by
      change _+_ - (_+_) = _
      rw [sum_sub_distrib]
      dsimp [den,num,localRaw]; ring
    rw [split]
    by_cases h1 : n = 1
    · subst n
      have hfactor : 1 ≤ 4*N*S :=
        le_trans (by norm_num : (1:ℝ) ≤ 4*1*1)
          (mul_le_mul (mul_le_mul_of_nonneg_left nodeN (by norm_num)) nodeS zero_le_one (by positivity))
      have hunit : 1/(4*N*S) ≤ 1 := (div_le_one (zero_lt_one.trans_le hfactor)).2 hfactor
      simp only [Fin.sum_univ_one, Nat.cast_one, log_one, div_zero, sub_zero]
      linarith [hm (0 : Fin 1), nonneg (0 : Fin 1)]
    by_cases heq : ∀ i j, (c i).mass = (c j).mass
    · have chbad : ∃ i, ¬ Perfect (c i) := by
        by_contra! H
        exact hbad ⟨h1,heq,H⟩
      obtain ⟨i,hi⟩ := chbad
      have hrec := ih i (ht.2 i) (childN i) (childS i) hi
      have hf := single_le_sum (fun j _ => nonneg j) (mem_univ i)
      linarith
    · push_neg at heq
      obtain ⟨i,j,hij⟩ := heq
      have hij' : i ≠ j := by rintro rfl; contradiction
      have hd : 2 ≤ n := by
        by_contra! H
        have hi := i.isLt
        have hj := j.isLt
        apply hij'; apply Fin.ext; omega
      choose q hq hmass using fun i => integral_mass (ht.2 i)
      have hdiff : q i ≠ q j := by
        rintro hq'; apply hij; rw [hmass, hmass, hq']
      have H := local_gap hd q hq ⟨i,j,hdiff⟩
      change 1/(4*(∑ i, (q i:ℝ))*log n) ≤ (∑ i, (q i:ℝ)) -
        (h (∑ i, (q i:ℝ)) - ∑ i, h (q i)) / log n at H
      simp_rw [← hmass] at H
      have htS : (∑ i, (c i).mass) ≤ S := (le_add_of_nonneg_left hw).trans hS
      have hn : n ≤ ∑ k, vertices (c k) := by
        calc n = ∑ _ : Fin n, 1 := by simp
             _ ≤ _ := sum_le_sum (fun k _ => one_le_vertices (c k))
      have hnN : (n:ℝ) ≤ N := by
        apply le_trans _ hN
        exact_mod_cast (show n ≤ vertices (.node w n c) from hn.trans (Nat.le_add_left _ _))
      have hlog := (Real.log_le_self (by positivity : 0 ≤ (n:ℝ))).trans hnN
      have hpos := log_pos (by exact_mod_cast (show 1 < n by omega) : (1:ℝ) < n)
      have hM : 0 < ∑ i, (c i).mass :=
        zero_lt_one.trans_le ((hm i).trans
          (single_le_sum (fun k _ => zero_le_one.trans (hm k)) (mem_univ i)))
      have hfactor : 4*(∑ i, (c i).mass)*log n ≤ 4*N*S := by
        calc _ ≤ 4*S*N := mul_le_mul (mul_le_mul_of_nonneg_left htS (by norm_num)) hlog
                  hpos.le (by positivity)
             _ = _ := by ring
      have hsm := one_div_le_one_div_of_le (by positivity) hfactor
      exact (hsm.trans H).trans (le_add_of_nonneg_right (sum_nonneg (fun k _ => nonneg k)))

/-- For N vertices of positive integer self-weights summing to S, a
non-full score is at most 1 − 1/(4 N (N−1) S²). -/
theorem score_gap {w : ℝ} {n : ℕ} {c : Fin n → CloneTree} (hn : 0 < n)
    (ht : Integral (.node w n c)) (hne : (CloneTree.node w n c).score ≠ 1) :
    let t := CloneTree.node w n c
    let N : ℝ := vertices t
    let S := t.mass
    1/(4*N*(N-1)*S^2) ≤ 1-t.score := by
  let t := CloneTree.node w n c
  let N : ℝ := vertices t
  let S := t.mass
  have occ := integral_occupied ht
  have hbad := mt (full_score_iff hn occ).2 hne
  have hgap := tree_deficit ht N S le_rfl le_rfl hbad
  have ms := mass_ge_one occ
  have hs : 0 < S := zero_lt_one.trans_le ms
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hden : 0 < t.den := add_pos_of_pos_of_nonneg
    (sum_pos (fun i _ => zero_lt_one.trans_le (mass_ge_one (occ.2 i))) Finset.univ_nonempty)
    (sum_nonneg (fun i _ => den_nonnegative (occ.2 i)))
  have hb : t.den ≤ (N-1)*S := den_bound occ
  have hN : 0 < N-1 := pos_of_mul_pos_left (hden.trans_le hb) hs.le
  have hN' : 0 < N := by linarith
  change 1/(4*N*(N-1)*S^2) ≤ 1 - t.num / t.den
  rw [one_sub_div hden.ne', le_div_iff₀ hden]
  apply le_trans _ hgap
  calc 1/(4*N*(N-1)*S^2)*t.den ≤ 1/(4*N*(N-1)*S^2)*((N-1)*S) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
       _ = _ := by field_simp; ring

/-- A returned feasible tree within half the separation from 1 is detected
as full by the exact integer branching verifier. -/
theorem half_gap_verifier {w : ℝ} {n : ℕ} {c : Fin n → CloneTree} (hn : 0 < n)
    (ht : Integral (.node w n c)) :
    let t := CloneTree.node w n c
    let N : ℝ := vertices t
    let S := t.mass
    let γ := 1/(4*N*(N-1)*S^2)
    1-t.score ≤ γ/2 ↔ Perfect t := by
  let t := CloneTree.node w n c
  let N : ℝ := vertices t
  let S := t.mass
  let γ := 1/(4*N*(N-1)*S^2)
  have occ := integral_occupied ht
  have hn' : 1 < vertices t := by
    let i : Fin n := ⟨0,hn⟩
    have h := (one_le_vertices (c i)).trans (single_le_sum
      (fun j _ => Nat.zero_le (vertices (c j))) (mem_univ i))
    change 1 < 1 + ∑ j, vertices (c j)
    omega
  have hN : (1:ℝ) < N := by dsimp [N]; exact_mod_cast hn'
  have hS : 0 < S := zero_lt_one.trans_le (mass_ge_one occ)
  have hmul : 0 < N-1 := by linarith
  have hNpos : 0 < N := by linarith
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  change 1-t.score ≤ γ/2 ↔ Perfect t
  constructor
  · intro H
    apply (full_score_iff hn occ).mp
    by_contra hnot
    have G : γ ≤ 1-t.score := score_gap hn ht hnot
    linarith
  · intro H
    have h : t.score = 1 := (full_score_iff hn occ).mpr H
    rw [h]; linarith

end
end Research.Matching.FullScoreGap
