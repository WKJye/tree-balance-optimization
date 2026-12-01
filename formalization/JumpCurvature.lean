import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

namespace HeavyJumpCurve
noncomputable section
open Set MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 800000

def delta (f : ℝ → ℝ) (x : ℝ) := f (x+1) - f x

private def D (f g : ℝ → ℝ) := ∀ x, 0 < x → HasDerivAt f (g x) x

private lemma diffD {f g : ℝ → ℝ} (h : D f g) : D (delta f) (delta g) := by
  intro x hx
  have h' := ((h (x+1) (by linarith)).comp x ((hasDerivAt_id x).add_const 1)).sub (h x hx)
  simpa [delta, Function.comp_def] using h'

private lemma meanD {f g : ℝ → ℝ} (h : D f g) {x : ℝ} (hx : 0 < x) :
    ∃ y, 0 < y ∧ delta f x = g y := by
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope f g (show x < x+1 by linarith)
    (fun u hu => (h u (lt_of_lt_of_le hx hu.1)).continuousAt.continuousWithinAt)
    (fun u hu => (h u (lt_trans hx hu.1)))
  refine ⟨y, lt_trans hx hy.1, ?_⟩
  simpa [delta] using he.symm

private lemma mean3 {f a b c : ℝ → ℝ} (hf : D f a) (ha : D a b) (hb : D b c)
    {x : ℝ} (hx : 0 < x) : ∃ y, 0 < y ∧ delta (delta (delta f)) x = c y := by
  obtain ⟨u,hu,he⟩ := meanD (diffD (diffD hf)) hx
  obtain ⟨v,hv,he'⟩ := meanD (diffD ha) hu
  obtain ⟨y,hy,he''⟩ := meanD hb hv
  exact ⟨y,hy,he.trans (he'.trans he'')⟩

private structure Jet where
  f : ℝ → ℝ
  d : ℝ → ℝ
  dd : ℝ → ℝ
  ddd : ℝ → ℝ
  h : D f d
  hd : D d dd
  hdd : D dd ddd

private def compJet (f g : Jet) (hg : ∀ x, 0 < x → 0 < g.f x) : Jet where
  f := f.f ∘ g.f
  d := fun x => f.d (g.f x)*g.d x
  dd := fun x => f.dd (g.f x)*(g.d x)^2 + f.d (g.f x)*g.dd x
  ddd := fun x => f.ddd (g.f x)*(g.d x)^3 + 3*f.dd (g.f x)*g.d x*g.dd x + f.d (g.f x)*g.ddd x
  h x hx := (f.h _ (hg x hx)).comp x (g.h x hx)
  hd x hx := by
    have t := ((f.hd _ (hg x hx)).comp x (g.h x hx)).mul (g.hd x hx)
    convert t using 1 <;> dsimp [Function.comp_def] <;> ring
  hdd x hx := by
    have t := (((f.hdd _ (hg x hx)).comp x (g.h x hx)).mul ((g.hd x hx).pow 2)).add
      (((f.hd _ (hg x hx)).comp x (g.h x hx)).mul (g.hdd x hx))
    convert t using 1 <;> dsimp [Function.comp_def] <;> ring

private def powerJet (z : ℝ) : Jet where
  f := fun x => x^z
  d := fun x => z*x^(z-1)
  dd := fun x => (z*(z-1))*x^(z-2)
  ddd := fun x => (z*(z-1)*(z-2))*x^(z-3)
  h x hx := by simpa using Real.hasDerivAt_rpow_const (p:=z) (Or.inl hx.ne')
  hd x hx := by
    have t := (Real.hasDerivAt_rpow_const (p:=z-1) (Or.inl hx.ne')).const_mul z
    convert t using 1 <;> rw [show z-1-1=z-2 by ring] <;> ring
  hdd x hx := by
    have t := (Real.hasDerivAt_rpow_const (p:=z-2) (Or.inl hx.ne')).const_mul (z*(z-1))
    convert t using 1 <;> rw [show z-2-1=z-3 by ring] <;> ring

private def fracJet (a : ℝ) (ha : 0 ≤ a) : Jet where
  f := fun y => y/(y+a)
  d := fun y => a/(y+a)^2
  dd := fun y => (-2*a)/(y+a)^3
  ddd := fun y => (6*a)/(y+a)^4
  h y hy := by
    have hn : y+a ≠ 0 := by linarith
    convert (hasDerivAt_id y).div ((hasDerivAt_id y).add_const a) hn using 1 <;>
      dsimp <;> field_simp <;> ring
  hd y hy := by
    have hn : y+a ≠ 0 := by linarith
    convert (hasDerivAt_const y a).div (((hasDerivAt_id y).add_const a).pow 2) (pow_ne_zero 2 hn) using 1 <;>
      dsimp <;> field_simp <;> ring
  hdd y hy := by
    have hn : y+a ≠ 0 := by linarith
    convert (hasDerivAt_const y (-2*a)).div (((hasDerivAt_id y).add_const a).pow 3) (pow_ne_zero 3 hn) using 1 <;>
      dsimp <;> field_simp <;> ring

def kernel (u z y : ℝ) := y^z/(y^z+(u-1))

theorem kernel_third_nonneg {u z y : ℝ} (hu : 1 ≤ u) (hz : z ∈ Icc 0 1) (hy : 0 < y) :
    0 ≤ delta (delta (delta (kernel u z))) y := by
  let J := compJet (fracJet (u-1) (by linarith)) (powerJet z)
    (fun x hx => Real.rpow_pos_of_pos hx z)
  obtain ⟨x,hx,e⟩ := mean3 J.h J.hd J.hdd hy
  change delta (delta (delta (kernel u z))) y = _ at e
  rw [e]
  change 0 ≤ ((6*(u-1))/(x^z+(u-1))^4)*(z*x^(z-1))^3 +
    3*((-2*(u-1))/(x^z+(u-1))^3)*(z*x^(z-1))*((z*(z-1))*x^(z-2)) +
    ((u-1)/(x^z+(u-1))^2)*((z*(z-1)*(z-2))*x^(z-3))
  have hA : 0 ≤ u-1 := by linarith
  have hB : 0 ≤ z := hz.1
  have hC : z-1 ≤ 0 := by linarith [hz.2]
  have hD : z-2 ≤ 0 := by linarith [hz.2]
  have base : 0 < x^z+(u-1) := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hx _) hA
  have dpos : 0 ≤ z*x^(z-1) := mul_nonneg hB (Real.rpow_nonneg hx.le _)
  have ddneg : z*(z-1)*x^(z-2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hB hC) (Real.rpow_nonneg hx.le _)
  have dddpos : 0 ≤ z*(z-1)*(z-2)*x^(z-3) := mul_nonneg
    (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hB hC) hD) (Real.rpow_nonneg hx.le _)
  apply add_nonneg (add_nonneg ?_ ?_) (mul_nonneg (div_nonneg hA (sq_nonneg _)) dddpos)
  · positivity
  · apply mul_nonneg_of_nonpos_of_nonpos _ ddneg
    apply mul_nonpos_of_nonpos_of_nonneg _ dpos
    apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    apply div_nonpos_of_nonpos_of_nonneg _ (pow_nonneg base.le _)
    linarith

private lemma tri (f : ℝ → ℝ) (x : ℝ) :
    delta (delta (delta f)) x = (f (x+3)+3*f (x+1))-(3*f (x+2)+f x) := by
  unfold delta
  rw [show x+1+1+1=x+3 by ring,show x+1+1=x+2 by ring]
  ring

private lemma integral_preserves {a b y : ℝ} (hab : a ≤ b) (k : ℝ → ℝ → ℝ)
    (hi : ∀ x, y ≤ x → IntervalIntegrable (fun t => k t x) volume a b)
    (hpos : ∀ t ∈ Icc a b, 0 ≤ delta (delta (delta (k t))) y) :
    0 ≤ delta (delta (delta (fun x => ∫ t in a..b, k t x))) y := by
  have h0 := hi y le_rfl
  have h1 := hi (y+1) (by linarith)
  have h2 := hi (y+2) (by linarith)
  have h3 := hi (y+3) (by linarith)
  have hu := intervalIntegral.integral_mono_on hab ((h2.const_mul 3).add h0)
    (h3.add (h1.const_mul 3)) (fun t ht => by
      have h := hpos t ht
      rw [tri] at h
      exact sub_nonneg.mp h)
  rw [intervalIntegral.integral_add (h2.const_mul 3) h0,
      intervalIntegral.integral_add h3 (h1.const_mul 3),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hu
  rw [tri]
  exact sub_nonneg.mpr hu

private def Q (u y : ℝ) := (Real.log (y+(u-1))-Real.log u)/Real.log y
def X (w y : ℝ) := (y+(w-1))*Real.log (y+(w-1))-w*Real.log w

private lemma kernel_cont {u y : ℝ} (hu : 1 ≤ u) (hy : 0 < y) :
    Continuous (fun z => kernel u z y) := by
  have hp : Continuous (fun z : ℝ => y^z) :=
    continuous_const.rpow continuous_id (fun _ => Or.inl hy.ne')
  exact hp.div (hp.add continuous_const) fun z =>
    (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hy z) (by linarith : 0 ≤ u-1)).ne'

private lemma int_kernel {u y : ℝ} (hu : 1 ≤ u) (hy : 1 < y) :
    (∫ z in (0:ℝ)..1, kernel u z y) = Q u y := by
  have hy0 : 0 < y := by linarith
  have ly : Real.log y ≠ 0 := (Real.log_pos hy).ne'
  let prim := fun z : ℝ => Real.log (y^z+(u-1))/Real.log y
  have hp (z : ℝ) : HasDerivAt prim (kernel u z y) z := by
    have h0 : 0 < y^z+(u-1) := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hy0 _) (by linarith)
    have h := ((((Real.hasStrictDerivAt_const_rpow hy0 z).hasDerivAt.add_const (u-1)).log h0.ne').div_const (Real.log y))
    convert h using 1
    unfold kernel
    field_simp
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hp z) ((kernel_cont hu hy0).intervalIntegrable 0 1)
  simpa [prim,Q,sub_div] using h

private lemma q_cont {w y : ℝ} (hw : 1 ≤ w) (hy : 1 < y) :
    ContinuousOn (fun u => Q u y) (uIcc 1 w) := by
  rw [uIcc_of_le hw]
  have ha : Continuous (fun u : ℝ => y+(u-1)) := by fun_prop
  have h1 : ContinuousOn (fun u : ℝ => Real.log (y+(u-1))) (Icc 1 w) :=
    ha.continuousOn.log (fun u hu => by dsimp; linarith [hu.1])
  have h2 := continuousOn_id.log (s:=Icc 1 w) (fun u hu => by dsimp; linarith [hu.1])
  exact (h1.sub h2).div_const _

private lemma int_Q {w y : ℝ} (hw : 1 ≤ w) (hy : 1 < y) :
    (∫ u in (1:ℝ)..w, Q u y) = X w y / Real.log y - y := by
  let prim := fun u => X u y / Real.log y
  have hp (u : ℝ) (hu : u ∈ uIcc 1 w) : HasDerivAt prim (Q u y) u := by
    rw [uIcc_of_le hw] at hu
    have p : y+(u-1) ≠ 0 := by linarith [hu.1]
    have p' : u ≠ 0 := by linarith [hu.1]
    have a : HasDerivAt (fun v : ℝ => y+(v-1)) 1 u := ((hasDerivAt_id u).sub_const 1).const_add y
    have t := ((a.mul (a.log p)).sub ((hasDerivAt_id u).mul (Real.hasDerivAt_log p'))).div_const (Real.log y)
    convert t using 1
    unfold Q
    dsimp
    field_simp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hp (q_cont hw hy).intervalIntegrable
  have hn := (Real.log_pos hy).ne'
  simpa [prim,X,hn] using h

private lemma normalized_nonneg {w y : ℝ} (hw : 1 ≤ w) (hy : 1 < y) :
    0 ≤ delta (delta (delta (fun x => X w x / Real.log x))) y := by
  have qPos (u : ℝ) (hu : u ∈ Icc 1 w) :
      0 ≤ delta (delta (delta (Q u))) y := by
    have h := integral_preserves (a:=0) (b:=1) (y:=y) (by norm_num) (fun z x => kernel u z x)
      (fun x hx => (kernel_cont hu.1 (by linarith : 0 < x)).intervalIntegrable 0 1)
      (fun z hz => kernel_third_nonneg hu.1 hz (by linarith))
    rw [tri] at h ⊢
    simpa only [int_kernel hu.1 (show 1<y+3 by linarith),int_kernel hu.1 (show 1<y+2 by linarith),
      int_kernel hu.1 (show 1<y+1 by linarith),int_kernel hu.1 hy] using h
  have h := integral_preserves hw Q (y:=y)
    (fun x hx => (q_cont hw (lt_of_lt_of_le hy hx)).intervalIntegrable) qPos
  rw [tri] at h ⊢
  simp only [int_Q hw (show 1<y+3 by linarith),int_Q hw (show 1<y+2 by linarith),
    int_Q hw (show 1<y+1 by linarith),int_Q hw hy] at h
  linarith

private lemma raw_negative {w y : ℝ} (hw : 1 ≤ w) (hy : 0 < y) :
    delta (delta (delta (X w))) y < 0 := by
  let A := fun x => x+(w-1)
  have hA (x : ℝ) : HasDerivAt A 1 x := (hasDerivAt_id x).add_const (w-1)
  have hp (x : ℝ) (hx : 0 < x) : 0 < A x := by dsimp [A]; linarith
  have h1 : D (X w) (fun x => 1+Real.log (A x)) := by
    intro x hx
    have h := ((hA x).mul ((hA x).log (hp x hx).ne')).sub_const (w*Real.log w)
    convert h using 1
    have ha := (hp x hx).ne'
    field_simp
    ring
  have h2 : D (fun x => 1+Real.log (A x)) (fun x => 1/(A x)) := by
    intro x hx
    exact ((hA x).log (hp x hx).ne').const_add 1
  have h3 : D (fun x => 1/A x) (fun x => -1/(A x)^2) := by
    intro x hx
    convert (hasDerivAt_const x (1:ℝ)).div (hA x) (hp x hx).ne' using 1 <;> ring
  obtain ⟨x,hx,e⟩ := mean3 h1 h2 h3 hy
  rw [e]
  exact div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (hp x hx))

/-- Strict negativity of the third finite difference of the entropy numerator correction. -/
theorem entropy_third_negative {w y : ℝ} (hw : 1 ≤ w) (hy : 1 < y) :
    delta (delta (delta (fun x => (1-Real.log 2/Real.log x)*X w x))) y < 0 := by
  have e := raw_negative hw (show 0<y by linarith)
  have h := normalized_nonneg hw hy
  have c : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [tri] at e h ⊢
  have p := mul_nonneg c.le h
  convert sub_neg.mpr (lt_of_lt_of_le e p) using 1 <;> ring


private lemma second_formula (f : ℝ → ℝ) (x : ℝ) :
    delta (delta f) x = (f (x+2)+f x)-2*f (x+1) := by
  unfold delta
  rw [show x+1+1=x+2 by ring]
  ring

private lemma kernel_second_nonpos {u z y : ℝ} (hu : 1 ≤ u) (hz : z ∈ Icc 0 1) (hy : 0 < y) :
    delta (delta (kernel u z)) y ≤ 0 := by
  let J := compJet (fracJet (u-1) (by linarith)) (powerJet z)
    (fun x hx => Real.rpow_pos_of_pos hx z)
  obtain ⟨v,hv,he⟩ := meanD (diffD J.h) hy
  obtain ⟨x,hx,he'⟩ := meanD J.hd hv
  have e := he.trans he'
  change delta (delta (kernel u z)) y = _ at e
  rw [e]
  change ((-2*(u-1))/(x^z+(u-1))^3)*(z*x^(z-1))^2 +
    ((u-1)/(x^z+(u-1))^2)*(z*(z-1)*x^(z-2)) ≤ 0
  have base : 0 < x^z+(u-1) := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hx _) (by linarith)
  apply add_nonpos
  · apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    apply div_nonpos_of_nonpos_of_nonneg _ (pow_nonneg base.le _)
    linarith
  · apply mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) (sq_nonneg _))
    apply mul_nonpos_of_nonpos_of_nonneg _ (Real.rpow_nonneg hx.le _)
    exact mul_nonpos_of_nonneg_of_nonpos hz.1 (by linarith [hz.2])

private lemma integral_preserves_second {a b y : ℝ} (hab : a ≤ b) (k : ℝ → ℝ → ℝ)
    (hi : ∀ x, y ≤ x → IntervalIntegrable (fun t => k t x) volume a b)
    (hpos : ∀ t ∈ Icc a b, delta (delta (k t)) y ≤ 0) :
    delta (delta (fun x => ∫ t in a..b, k t x)) y ≤ 0 := by
  have h0 := hi y le_rfl
  have h1 := hi (y+1) (by linarith)
  have h2 := hi (y+2) (by linarith)
  have hu := intervalIntegral.integral_mono_on hab (h2.add h0) (h1.const_mul 2) (fun t ht => by
    have h := hpos t ht
    rw [second_formula] at h
    exact sub_nonpos.mp h)
  rw [intervalIntegral.integral_add h2 h0,intervalIntegral.integral_const_mul] at hu
  rw [second_formula]
  exact sub_nonpos.mpr hu

/-- Discrete concavity of the normalized weighted star entropy. -/
theorem normalized_second_nonpos {w y : ℝ} (hw : 1 ≤ w) (hy : 1 < y) :
    delta (delta (fun x => X w x / Real.log x)) y ≤ 0 := by
  have qNeg (u : ℝ) (hu : u ∈ Icc 1 w) : delta (delta (Q u)) y ≤ 0 := by
    have h := integral_preserves_second (a:=0) (b:=1) (y:=y) (by norm_num) (fun z x => kernel u z x)
      (fun x hx => (kernel_cont hu.1 (by linarith : 0 < x)).intervalIntegrable 0 1)
      (fun z hz => kernel_second_nonpos hu.1 hz (by linarith))
    rw [second_formula] at h ⊢
    simpa only [int_kernel hu.1 (show 1<y+2 by linarith),
      int_kernel hu.1 (show 1<y+1 by linarith),int_kernel hu.1 hy] using h
  have h := integral_preserves_second hw Q (y:=y)
    (fun x hx => (q_cont hw (lt_of_lt_of_le hy hx)).intervalIntegrable) qNeg
  rw [second_formula] at h ⊢
  simp only [int_Q hw (show 1<y+2 by linarith),int_Q hw (show 1<y+1 by linarith),int_Q hw hy] at h
  linarith

end
end HeavyJumpCurve
