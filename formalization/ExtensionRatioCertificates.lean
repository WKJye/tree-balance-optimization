import ExtensionFullScoreGap
import Mathlib.Data.Rat.Cast.Order

/-! E01/E02. Certified integer approximations to mixed-arity entropy and
exact comparisons of ratios of common-base logarithms. -/

noncomputable section
namespace Research.RatioCertificates
open ExtensionExtrema CloneTree Finset Real
open Research.Matching.FullScoreGap (vertices)

def localCoeff (d : ℕ) (x : ℝ) := h x / log d

/-- Integer numerator actually accumulated by the rounded tree objective. -/
def rounded (coeff : ℕ → ℝ → ℤ) : CloneTree → ℤ
  | .node _ d c =>
    (if 2 ≤ d then coeff d (∑ i, (c i).mass) - ∑ i, coeff d (c i).mass else 0) +
      ∑ i, rounded coeff (c i)

def terms : CloneTree → ℕ
  | .node _ d c => (if 2 ≤ d then d+1 else 0) + ∑ i, terms (c i)

def leafCount : CloneTree → ℕ
  | .node _ d c => if d = 0 then 1 else ∑ i, leafCount (c i)

def NoUnary : CloneTree → Prop
  | .node _ d c => d ≠ 1 ∧ ∀ i, NoUnary (c i)

theorem terms_nodes (t : CloneTree) : terms t + 2 ≤ 2*vertices t := by
  induction t with
  | node w d c ih =>
    have H := sum_le_sum (fun i (_ : i ∈ univ) => ih i)
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id,
      ← mul_sum] at H
    simp only [terms,vertices]
    split_ifs <;> omega

theorem terms_leaves {t : CloneTree} (hu : NoUnary t) :
    terms t + 3 ≤ 3*leafCount t := by
  induction t with
  | node w d c ih =>
    obtain ⟨hun,hc⟩ := hu
    have H := sum_le_sum (fun i (_ : i ∈ univ) => ih i (hc i))
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id,
      ← mul_sum] at H
    by_cases hz : d=0
    · subst d; simp [terms,leafCount]
    · simp [terms,leafCount,show 2 ≤ d by omega,hz]
      omega

/-- The finite coefficient table only has to enclose values actually read
at vertices of the particular candidate. -/
def Accurate (coeff : ℕ → ℝ → ℤ) (Q : ℝ) : CloneTree → Prop
  | .node _ d c =>
    (2 ≤ d →
      |(coeff d (∑ i, (c i).mass):ℝ) - Q*localCoeff d (∑ i, (c i).mass)| ≤ 1 ∧
      ∀ i, |(coeff d (c i).mass:ℝ) - Q*localCoeff d (c i).mass| ≤ 1) ∧
      ∀ i, Accurate coeff Q (c i)

theorem numerator_error (coeff : ℕ → ℝ → ℤ) (Q : ℝ) (t : CloneTree)
    (hc : Accurate coeff Q t) :
    |(rounded coeff t:ℝ)-Q*t.num| ≤ terms t := by
  induction t with
  | node w d c ih =>
    let S := ∑ i, (c i).mass
    have ch := (abs_sum_le_sum_abs (fun i : Fin d => (rounded coeff (c i):ℝ)-Q*(c i).num)
      univ).trans (sum_le_sum (fun i _ => ih i (hc.2 i)))
    simp only [sum_sub_distrib, ← mul_sum] at ch
    have localErr :
        |(↑(if 2≤d then coeff d S - ∑ i, coeff d (c i).mass else 0):ℝ) -
          Q*((h S-∑ i, h (c i).mass)/log d)| ≤ ((if 2≤d then d+1 else 0 : ℕ):ℝ) := by
      split_ifs with hd
      · have p := (hc.1 hd).1
        have q := (abs_sum_le_sum_abs
          (fun i : Fin d => (coeff d (c i).mass:ℝ)-Q*localCoeff d (c i).mass) univ).trans
          (sum_le_sum (fun i _ => (hc.1 hd).2 i))
        simp only [sum_sub_distrib, ← mul_sum, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
          mul_one,localCoeff,← sum_div] at q
        push_cast
        change |(coeff d S:ℝ)-Q*(h S/log d)| ≤ 1 at p
        calc _ = |((coeff d S:ℝ)-Q*(h S/log d)) -
              ((∑ i, (coeff d (c i).mass:ℝ))-Q*((∑ i, h (c i).mass)/log d))| := by
                congr 1; ring
             _ ≤ _ := (abs_sub _ _).trans (by linarith only [p,q])
      · interval_cases d <;> simp [S,h]
    change |(↑((_ : ℤ) + _):ℝ)-Q*(_+_)| ≤ (↑((_ : ℕ)+_):ℝ)
    push_cast
    rw [mul_add, add_sub_add_comm]
    push_cast at localErr
    exact (abs_add_le ..).trans (add_le_add localErr (by simpa using ch))

/-- A uniform numerator error gives the same certified interval for both
optimization directions. The witness costs at most twice the pointwise error. -/
theorem minimum_interval {ι : Type*} (r s : ι → ℝ) (E : ℝ)
    (ha : ∀ i, |r i-s i| ≤ E) {i j : ι}
    (hi : ∀ k, r i ≤ r k) (hj : ∀ k, s j ≤ s k) :
    |r i-s j| ≤ E ∧ r j-r i ≤ 2*E := by
  have a := abs_le.mp (ha i)
  have b := abs_le.mp (ha j)
  exact ⟨abs_le.mpr ⟨by linarith [hj i],by linarith [hi j]⟩,by linarith [hj i]⟩

theorem maximum_interval {ι : Type*} (r s : ι → ℝ) (E : ℝ)
    (ha : ∀ i, |r i-s i| ≤ E) {i j : ι}
    (hi : ∀ k, r k ≤ r i) (hj : ∀ k, s k ≤ s j) :
    |r i-s j| ≤ E ∧ r i-r j ≤ 2*E := by
  have a := abs_le.mp (ha i)
  have b := abs_le.mp (ha j)
  exact ⟨abs_le.mpr ⟨by linarith [hi j],by linarith [hj i]⟩,by linarith [hj i]⟩

theorem score_error (coeff : ℕ → ℝ → ℤ) {Q C B : ℝ} (hq : 0 < Q) (hB : 0 < B)
    (t : CloneTree) (hc : Accurate coeff Q t) (hC : (terms t:ℝ) ≤ C) (hden : B ≤ t.den) :
    |t.score - (rounded coeff t:ℝ)/(Q*t.den)| ≤ C/(Q*B) := by
  have hd := hB.trans_le hden
  have h := (numerator_error coeff Q t hc).trans hC
  have H : t.score-(rounded coeff t:ℝ)/(Q*t.den) = -((rounded coeff t:ℝ)-Q*t.num)/(Q*t.den) := by
    unfold score; field_simp; ring
  rw [H,abs_div,abs_neg,abs_of_pos (mul_pos hq hd)]
  exact (div_le_div_of_nonneg_right h (mul_pos hq hd).le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans h) (mul_pos hq hB)
      (mul_le_mul_of_nonneg_left hden hq.le))

/-- If the rounded residual margin dominates the uniform rounding error,
the true minimum is unique, with strict inequality against every competitor. -/
theorem strict_minimum {ι : Type*} (A B U : ι → ℝ) (x : ι) {Q C H k : ℝ}
    (hq : 0 < Q) (hb : ∀ i, 0 < B i) (hH : ∀ i, B i ≤ H)
    (he : ∀ i, |U i-Q*A i| ≤ C) (hk : C*(1+H/B x)<k)
    (margin : ∀ y, y≠x → k ≤ U y-(U x/B x)*B y) :
    ∀ y, y≠x → A x/B x < A y/B y := by
  intro y hy
  have h1 := (abs_le.mp (he y)).2
  have h2 := (abs_le.mp (he x)).1
  have hc := (abs_nonneg _).trans (he x)
  have hden := hb x
  have hmargin := margin y hy
  have hymul : C*(1+B y/B x) ≤ C*(1+H/B x) :=
    mul_le_mul_of_nonneg_left (by gcongr; exact hH y) hc
  have hv := mul_le_mul_of_nonneg_right h2 (div_nonneg (hb y).le hden.le)
  have hswap : U x/B x*B y = U x*(B y/B x) := by ring
  rw [hswap] at hmargin
  have hh : Q * ((A x * (B y / B x))) < Q * A y := by
    nlinarith only [h1,hv,hmargin,hymul,hk]
  have H' := (mul_lt_mul_left hq).mp hh
  rw [div_lt_div_iff₀ hden (hb y)]
  apply (div_lt_iff₀ hden).mp
  convert H' using 1
  ring

theorem strict_maximum {ι : Type*} (A B U : ι → ℝ) (x : ι) {Q C H k : ℝ}
    (hq : 0 < Q) (hb : ∀ i, 0 < B i) (hH : ∀ i, B i ≤ H)
    (he : ∀ i, |U i-Q*A i| ≤ C) (hk : C*(1+H/B x)<k)
    (margin : ∀ y, y≠x → U y-(U x/B x)*B y ≤ -k) :
    ∀ y, y≠x → A y/B y < A x/B x := by
  have hε (i) : |(-U i)-Q*(-A i)| ≤ C := by
    rw [show (-U i)-Q*(-A i)=-(U i-Q*A i) by ring,abs_neg]; exact he i
  have hm (y) (hy : y≠x) : k ≤ -U y-((-U x)/B x)*B y := by
    rw [neg_div,neg_mul]; linarith [margin y hy]
  intro y hy
  simpa only [neg_div,neg_lt_neg_iff] using
    strict_minimum (fun i => -A i) B (fun i => -U i) x hq hb hH hε hk hm y hy

/-- Exact rational separation used by the pure integer grid search.
Numerators may be negative. -/
theorem grid_separation (p q : ℤ) (a b H : ℕ) (ha : 0<a) (hb : 0<b)
    (haH : a≤H) (hbH : b≤H) (hne : (p:ℝ)/a ≠ (q:ℝ)/b) :
    1/(H:ℝ)^2 ≤ |(p:ℝ)/a - (q:ℝ)/b| := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hprod := mul_pos ha' hb'
  let z : ℤ := p*b-q*a
  have hz : z ≠ 0 := by
    intro he
    apply hne
    apply (div_eq_div_iff ha'.ne' hb'.ne').mpr
    exact_mod_cast sub_eq_zero.mp he
  have hi : (1:ℤ) ≤ |z| := by
    have := abs_pos.mpr hz
    omega
  have hr : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast hi
  have eq : (p:ℝ)/a-(q:ℝ)/b = (z:ℝ)/(a*b) := by
    dsimp [z]; push_cast; field_simp; ring
  rw [eq, abs_div, abs_of_pos hprod]
  refine (one_div_le_one_div_of_le hprod ?_).trans (div_le_div_of_nonneg_right hr hprod.le)
  rw [sq]
  exact mul_le_mul (by exact_mod_cast haH) (by exact_mod_cast hbH) hb'.le (by positivity)

/-- Inputs of the fixed-base algorithm may include internal zero weights. -/
def NaturalMass : CloneTree → Prop
  | .node w n c => (∃ k : ℕ, (CloneTree.node w n c).mass=k) ∧ ∀ i, NaturalMass (c i)

def massNat (t : CloneTree) := ⌊t.mass⌋₊

private theorem cast_mass {t : CloneTree} (ht : NaturalMass t) : (massNat t : ℝ)=t.mass := by
  cases t with
  | node w d c =>
    obtain ⟨⟨k,hk⟩,_⟩ := ht
    simp [massNat,hk]

private def pwr (k : ℕ) : ℚ := (max 1 (k:ℚ))^k

private theorem pwr_pos (k : ℕ) : 0 < pwr k :=
  pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _

private theorem log_pwr (k : ℕ) : log (pwr k : ℝ)=h k := by
  cases k with
  | zero => simp [pwr, h]
  | succ k =>
    have hmax : max (1:ℚ) (k+1:ℕ) = (k+1:ℕ) := max_eq_right (by exact_mod_cast Nat.le_add_left 1 k)
    simp [pwr,hmax,Real.log_pow,h]

/-- Positive rational product representing the exponential of the scaled numerator. -/
def product (expo : ℕ → ℕ) : CloneTree → ℚ
  | .node _ d c =>
      (if 2≤d then (pwr (∑ i, massNat (c i)) / ∏ i, pwr (massNat (c i)))^(expo d) else 1) *
      ∏ i, product expo (c i)

private theorem product_pos (e : ℕ → ℕ) (t : CloneTree) : 0 < product e t := by
  induction t with
  | node w d c ih =>
    unfold product
    apply mul_pos _ (prod_pos (fun i _ => ih i))
    split_ifs
    · exact pow_pos (div_pos (pwr_pos _) (prod_pos (fun _ _ => pwr_pos _))) _
    · exact zero_lt_one

/-- Local common-base exponents are required only at occurring branch degrees. -/
def Compatible (b L : ℕ) (e : ℕ → ℕ) : CloneTree → Prop
  | .node _ d c => (2≤d → ∃ j:ℕ, d=b^j ∧ L=j*e d) ∧ ∀ i, Compatible b L e (c i)

/-- The positive rational product has exactly the logarithm in the true
mixed-arity numerator; no approximation of a logarithm is used. -/
theorem product_identity {b L : ℕ} (e : ℕ → ℕ) (t : CloneTree)
    (hm : NaturalMass t) (hc : Compatible b L e t) :
    log (product e t : ℝ) = L*log b*t.num := by
  induction t with
  | node w d c ih =>
    have kids (i) := ih i (hm.2 i) (hc.2 i)
    have hkid (i : Fin d) : (product e (c i):ℝ) ≠ 0 := by exact_mod_cast (product_pos e (c i)).ne'
    have hp (k : ℕ) : (pwr k:ℝ)≠0 := by exact_mod_cast (pwr_pos k).ne'
    have hpall : (∏ i, (pwr (massNat (c i)):ℝ))≠0 := prod_ne_zero_iff.mpr (fun i _ => hp _)
    have hall : (∏ i, (product e (c i):ℝ))≠0 := prod_ne_zero_iff.mpr (fun i _ => hkid i)
    have heq (i) : (massNat (c i):ℝ) = (c i).mass := cast_mass (hm.2 i)
    by_cases hd : 2≤d
    · obtain ⟨j,hj,hL⟩ := hc.1 hd
      have hLd : (L:ℝ)*log b = (e d)*log d := by
        have hh : log (d:ℝ) = j * log b := by rw [hj,Nat.cast_pow,log_pow]
        rw [hL, Nat.cast_mul, hh]; ring
      have hlog : log (d:ℝ)≠0 := (log_pos (by exact_mod_cast (show 1<d by omega))).ne'
      simp only [product,if_pos hd,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_prod,
        log_mul (pow_ne_zero _ (div_ne_zero (hp _) hpall)) hall,log_pow,
        log_div (hp _) hpall,log_prod univ _ (fun i _ => hp (massNat (c i))),log_prod univ _ (fun i _ => hkid i),
        log_pwr,Nat.cast_sum,heq,kids,←mul_sum,num]
      rw [hLd]
      field_simp
      ring
    · have hl : (h (∑ i, (c i).mass)-∑ i, h (c i).mass)/log d=0 := by
        interval_cases d <;> simp [h]
      simp only [product,if_neg hd,one_mul,Rat.cast_prod,log_prod univ _ (fun i _ => hkid i),
        kids,←mul_sum,num,hl,zero_add]

/-- Exact score ordering by cross powers of the rational products. Both
strict order and equality follow, including logarithmic ties. -/
theorem common_base_compare {b L : ℕ} (e : ℕ → ℕ) (x y : CloneTree)
    (hb : 2 ≤ b) (hL : 0 < L)
    (hx : NaturalMass x) (hy : NaturalMass y) (cx : Compatible b L e x) (cy : Compatible b L e y)
    (dx dy : ℕ) (hxD : x.den=dx) (hyD : y.den=dy) (px : 0<dx) (py : 0<dy) :
    x.score ≤ y.score ↔ (product e x)^dy ≤ (product e y)^dx := by
  have hd₁ : (0:ℝ)<dx := by exact_mod_cast px
  have hd₂ : (0:ℝ)<dy := by exact_mod_cast py
  have hl : (0:ℝ)<L*log b := mul_pos (by exact_mod_cast hL)
    (log_pos (by exact_mod_cast (show 1<b by omega)))
  have xp : (0:ℝ) < (product e x:ℝ) := by exact_mod_cast product_pos e x
  have yp : (0:ℝ) < (product e y:ℝ) := by exact_mod_cast product_pos e y
  have H : (product e x)^dy ≤ (product e y)^dx ↔
      log ((product e x : ℝ)^dy) ≤ log ((product e y : ℝ)^dx) := by
    rw [log_le_log_iff (pow_pos xp _) (pow_pos yp _)]
    norm_cast
  rw [score,score,hxD,hyD,div_le_div_iff₀ hd₁ hd₂,H,log_pow,log_pow,
    product_identity e x hx cx,product_identity e y hy cy]
  constructor <;> intro h
  · nlinarith only [mul_le_mul_of_nonneg_left h hl.le]
  · apply (mul_le_mul_left hl).mp
    linarith only [h]

/-- On a finite labelled family with a genuinely unique minimum, increasing
the rounding scale eventually certifies every prescribed finite penalty.
The rounded coefficients may vary arbitrarily inside their enclosures. -/
theorem eventually_strict_margin {ι : Type*} [Finite ι] (A B penalty : ι → ℝ)
    (x : ι) (hB : ∀ i, 0 < B i) (C : ℝ)
    (hopt : ∀ y, y≠x → A x/B x < A y/B y) :
    ∀ᶠ Q : ℝ in Filter.atTop, ∀ U : ι → ℝ, (∀ i, |U i-Q*A i| ≤ C) →
      ∀ y, y≠x → penalty y ≤ U y-(U x/B x)*B y := by
  classical
  have step (y : ι) : ∀ᶠ Q : ℝ in Filter.atTop, ∀ U : ι → ℝ,
      (∀ i, |U i-Q*A i| ≤ C) → y≠x → penalty y ≤ U y-(U x/B x)*B y := by
    by_cases e : y=x
    · exact Filter.Eventually.of_forall (fun _ _ _ ne => (ne e).elim)
    let d := A y-A x*(B y/B x)
    have hpos : 0 < d := by
      have h := (div_lt_div_iff₀ (hB x) (hB y)).mp (hopt y e)
      apply sub_pos.mpr
      rw [← mul_div_assoc,div_lt_iff₀ (hB x)]
      exact h
    filter_upwards [Filter.eventually_ge_atTop ((penalty y+C*(1+B y/B x))/d)]
      with Q hQ
    intro U he _
    have clearance := (div_le_iff₀ hpos).mp hQ
    have a := (abs_le.mp (he y)).1
    have b := mul_le_mul_of_nonneg_right (abs_le.mp (he x)).2
      (div_nonneg (hB y).le (hB x).le)
    dsimp [d] at clearance
    rw [show U x / B x * B y = U x * (B y / B x) by ring]
    nlinarith only [a,b,clearance]
  filter_upwards [Filter.eventually_all.mpr step] with Q hQ
  exact fun U he y => hQ y U he

/-- A surrogate family separated by δ has at most one attainable value in
a narrower bracket. A right-endpoint minimum-residual witness therefore
attains the actual discrete minimum. -/
theorem bracket_min {ι : Type*} (U B : ι → ℝ) (hB : ∀ i, 0 < B i) (x y : ι)
    {lo hi δ : ℝ} (hwidth : hi-lo < δ)
    (sep : ∀ i j, U i/B i ≠ U j/B j → δ ≤ |U i/B i-U j/B j|)
    (hopt : ∀ i, U x/B x ≤ U i/B i) (hl : lo ≤ U x/B x) (hh : U x/B x ≤ hi)
    (oracle : ∀ i, U y-hi*B y ≤ U i-hi*B i) :
    U y/B y=U x/B x := by
  have a := hopt y
  have b := oracle x
  have z := (div_le_iff₀ (hB x)).mp hh
  have t : U y/B y ≤ hi := (div_le_iff₀ (hB y)).mpr (by linarith)
  by_contra hn
  have G := sep y x hn
  rw [abs_of_nonneg (sub_nonneg.mpr a)] at G
  linarith

theorem bracket_max {ι : Type*} (U B : ι → ℝ) (hB : ∀ i, 0 < B i) (x y : ι)
    {lo hi δ : ℝ} (hwidth : hi-lo < δ)
    (sep : ∀ i j, U i/B i ≠ U j/B j → δ ≤ |U i/B i-U j/B j|)
    (hopt : ∀ i, U i/B i ≤ U x/B x) (hl : lo ≤ U x/B x) (hh : U x/B x ≤ hi)
    (oracle : ∀ i, U i-lo*B i ≤ U y-lo*B y) :
    U y/B y=U x/B x := by
  have a := hopt y
  have b := oracle x
  have z := (le_div_iff₀ (hB x)).mp hl
  have t : lo ≤ U y/B y := (le_div_iff₀ (hB y)).mpr (by linarith)
  by_contra hn
  have G := sep x y (Ne.symm hn)
  rw [abs_of_nonneg (sub_nonneg.mpr a)] at G
  linarith

end Research.RatioCertificates
