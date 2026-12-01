import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-! Strict crossing of weighted broom scores. Real arguments allow interpolation of head sizes. -/
noncomputable section
open Real Set
namespace HeavyMono

def a (x : ℝ) := 1 - log 2 / log (1+x)
def h (x w : ℝ) := (w+x)*log (w+x) - w*log w
def ell (x w : ℝ) := log (w+x) - log w
def f (x w : ℝ) := a x * h x w
def qnum (t x w : ℝ) := f x w - f t w
def qone (t x w : ℝ) := a x * ell x w - a t * ell t w
def qtwo (t x w : ℝ) := a x * (1/(w+x)-1/w) - a t * (1/(w+t)-1/w)
def gap (t x w : ℝ) := w+(x+t-1)/2
def bridge (t x w : ℝ) := (w+x)*qnum t x w-2*(gap t x w)^2*qone t x w

lemma a_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ a x := by
  unfold a
  have lx : 0 < log (1+x) := log_pos (by linarith)
  have h2 : log 2 ≤ log (1+x) := log_le_log (by norm_num) (by linarith)
  exact sub_nonneg.mpr ((div_le_one lx).mpr h2)

lemma a_lt_one {x : ℝ} (hx : 1 ≤ x) : a x < 1 := by
  unfold a
  have : 0 < log 2 / log (1+x) := div_pos (log_pos (by norm_num)) (log_pos (by linarith))
  linarith

lemma a_lt {t x : ℝ} (ht : 1 ≤ t) (htx : t < x) : a t < a x := by
  have ht' : 0 < log (1+t) := log_pos (by linarith)
  have hx' : 0 < log (1+x) := log_pos (by linarith)
  have hlt : log (1+t) < log (1+x) := log_lt_log (by linarith) (by linarith)
  unfold a
  have := div_lt_div_of_pos_left (log_pos (show (1:ℝ)<2 by norm_num)) ht' hlt
  linarith

lemma ell_pos {x w : ℝ} (hw : 1 ≤ w) (hx : 0 < x) : 0 < ell x w := by
  exact sub_pos.mpr (log_lt_log (by linarith) (by linarith))
lemma ell_lt {t x w : ℝ} (hw : 1 ≤ w) (ht : 1 ≤ t) (htx : t < x) : ell t w < ell x w := by
  unfold ell
  exact sub_lt_sub_right (log_lt_log (by linarith) (by linarith)) _
lemma h_expand (x w : ℝ) : h x w = x*log w + (w+x)*ell x w := by
  unfold h ell
  ring
lemma qone_pos {t x w : ℝ} (hw : 1 ≤ w) (ht : 1 ≤ t) (htx : t < x) :
    0 < qone t x w := by
  have a1 := a_lt ht htx
  have ex := ell_pos hw (by linarith : 0<x)
  have et := ell_lt hw ht htx
  unfold qone
  nlinarith [mul_pos (sub_pos.mpr a1) ex, mul_nonneg (a_nonneg ht) (sub_nonneg.mpr et.le)]

lemma qnum_ge_y_qone {t x w : ℝ} (hw : 1 ≤ w) (ht : 1 ≤ t) (htx : t < x) :
    (w+x)*qone t x w ≤ qnum t x w := by
  have h0 : 0 ≤ a x*x - a t*t := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (a_lt ht htx).le) (by linarith : 0 ≤ x),
      mul_nonneg (a_nonneg ht) (sub_nonneg.mpr htx.le)]
  have h1 := mul_nonneg h0 (log_nonneg hw)
  have h2 := mul_nonneg (mul_nonneg (a_nonneg ht) (sub_nonneg.mpr htx.le))
    (ell_pos hw (by linarith : 0<t)).le
  unfold qnum qone f
  rw [h_expand x, h_expand t]
  linarith only [show 0 ≤ (a x*x-a t*t)*log w+a t*(x-t)*ell t w by linarith,
    show a x*(x*log w+(w+x)*ell x w)-a t*(t*log w+(w+t)*ell t w) -
      (w+x)*(a x*ell x w-a t*ell t w) =
      (a x*x-a t*t)*log w + a t*(x-t)*ell t w by ring]

lemma qnum_pos {t x w : ℝ} (hw : 1 ≤ w) (ht : 1 ≤ t) (htx : t < x) :
    0 < qnum t x w :=
  lt_of_lt_of_le (mul_pos (by linarith : 0 < w+x) (qone_pos hw ht htx))
    (qnum_ge_y_qone hw ht htx)

lemma ell_upper {u v : ℝ} (hu : 0<u) (hv : 0<v) :
    log v - log u ≤ (v-u)/u := by
  rw [← log_div hv.ne' hu.ne']
  have := log_le_sub_one_of_pos (div_pos hv hu)
  convert this using 1
  field_simp

lemma neg_y_qtwo_ge_qone {t x w : ℝ} (hw : 1 ≤ w) (ht : 1 ≤ t) (htx : t < x) :
    qone t x w ≤ -(w+x)*qtwo t x w := by
  have hw0 : 0<w := by linarith
  have hy : 0<w+x := by linarith
  have hb : 0<w+t := by linarith
  have hx : ell x w ≤ x/w := by
    simpa [ell] using ell_upper hw0 hy
  have hxt : ell x w - ell t w ≤ (x-t)/(w+t) := by
    have hh := ell_upper hb hy
    simp only [ell]
    convert hh using 1 <;> ring
  have alg : -(w+x)*qtwo t x w = (a x-a t)*(x/w) + a t*((x-t)/(w+t)) := by
    unfold qtwo
    field_simp
    <;> ring
  rw [alg]
  unfold qone
  nlinarith [mul_nonneg (sub_nonneg.mpr (a_lt ht htx).le) (sub_nonneg.mpr hx),
    mul_nonneg (a_nonneg ht) (sub_nonneg.mpr hxt)]

lemma h_deriv {x w : ℝ} (hw : 0<w) (hy : 0<w+x) :
    HasDerivAt (h x) (ell x w) w := by
  have y := (hasDerivAt_id w).add_const x
  have yd := y.mul (y.log hy.ne')
  have wd := (hasDerivAt_id w).mul (Real.hasDerivAt_log hw.ne')
  convert yd.sub wd using 1
  dsimp [ell]; field_simp

lemma ell_deriv {x w : ℝ} (hw : 0<w) (hy : 0<w+x) :
    HasDerivAt (ell x) (1/(w+x)-1/w) w := by
  have y := (hasDerivAt_id w).add_const x
  convert (y.log hy.ne').sub (Real.hasDerivAt_log hw.ne') using 1 <;> simp [ell, one_div]

lemma qnum_deriv {t x w : ℝ} (hw : 0<w) (hy : 0<w+x) (hb : 0<w+t) :
    HasDerivAt (qnum t x) (qone t x w) w := by
  exact ((h_deriv hw hy).const_mul (a x)).sub ((h_deriv hw hb).const_mul (a t))

lemma qone_deriv {t x w : ℝ} (hw : 0<w) (hy : 0<w+x) (hb : 0<w+t) :
    HasDerivAt (qone t x) (qtwo t x w) w := by
  exact ((ell_deriv hw hy).const_mul (a x)).sub ((ell_deriv hw hb).const_mul (a t))

lemma bridge_deriv {t x w : ℝ} (hw : 0<w) (hy : 0<w+x) (hb : 0<w+t) :
    HasDerivAt (bridge t x)
      (qnum t x w + (w+x-4*gap t x w)*qone t x w-2*(gap t x w)^2*qtwo t x w) w := by
  have hd : HasDerivAt (gap t x) 1 w := (hasDerivAt_id w).add_const _
  have hh := (((hasDerivAt_id w).add_const x).mul (qnum_deriv hw hy hb)).sub
    (((hd.pow 2).const_mul 2).mul (qone_deriv hw hy hb))
  convert hh using 1
  dsimp; ring

lemma bridge_mono {t x : ℝ} (ht : 1 ≤ t) (htx : t < x) :
    MonotoneOn (bridge t x) (Ici 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · intro w hw
    exact (bridge_deriv (by linarith [mem_Ici.mp hw]) (by linarith [mem_Ici.mp hw])
      (by linarith [mem_Ici.mp hw])).continuousAt.continuousWithinAt
  · intro w hw
    have hw' : 1 ≤ w := interior_subset hw
    exact (bridge_deriv (by linarith) (by linarith) (by linarith)).differentiableAt.differentiableWithinAt
  · intro w hwi
    have hw : 1 ≤ w := interior_subset hwi
    rw [(bridge_deriv (t:=t) (x:=x) (by linarith) (by linarith) (by linarith)).deriv]
    have A := qnum_ge_y_qone hw ht htx
    have B := neg_y_qtwo_ge_qone hw ht htx
    have C := qone_pos hw ht htx
    have D : 0 < w+x := by linarith
    let d := gap t x w
    change 0 ≤ qnum t x w + (w+x-4*d)*qone t x w-2*d^2*qtwo t x w
    apply nonneg_of_mul_nonneg_right _ D
    nlinarith only [mul_nonneg (sub_nonneg.mpr A) D.le,
      mul_nonneg (sub_nonneg.mpr B) (sq_nonneg d),
      mul_nonneg (sq_nonneg (w+x-d)) C.le]


lemma initial_log_bound {b v : ℝ} (hb : 2≤b) (hv : 1/b≤v) :
    (2-v^2-2*(v+2)/b+1/b^2)*log (1+v) < 2*(1+v)*v*log (b/2) := by
  have hb0 : 0<b := by linarith
  have hr : 0<1/b := by positivity
  have hv0 : 0<v := lt_of_lt_of_le hr hv
  have hl : 0<log (1+v) := log_pos (by linarith)
  have hL : 0≤log (b/2) := log_nonneg (by linarith)
  let r := 1/b
  have hr0 : 0<r := hr
  have hvr : r≤v := hv
  let E := 2-v^2-2*(v+2)*r+r^2
  have hE : E < 2-4*r := by
    dsimp [E]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hvr) (by linarith : 0≤v+r),
      mul_pos hv0 hr0]
  have hcoef : 2-v^2-2*(v+2)/b+1/b^2=E := by
    dsimp [E,r]; ring
  rw [hcoef]
  have hlog : 1-2*r ≤ log (b/2) := by
    have hh := log_le_sub_one_of_pos (show 0<2/b by positivity)
    rw [log_div (by norm_num) hb0.ne'] at hh
    rw [log_div hb0.ne' (by norm_num)]
    dsimp [r]; linarith only [hh, show 2*(1/b)=2/b by ring]
  by_cases he : E<0
  · exact lt_of_lt_of_le (mul_neg_of_neg_of_pos he hl) (by positivity)
  · have hlv : log (1+v) ≤ v := by
      simpa using log_le_sub_one_of_pos (by linarith : 0<1+v)
    calc
      E*log (1+v) ≤ E*v := mul_le_mul_of_nonneg_left hlv (le_of_not_gt he)
      _ < (2-4*r)*v := mul_lt_mul_of_pos_right hE hv0
      _ ≤ 2*(1+v)*v*log (b/2) := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hlog) hv0.le, mul_nonneg (sq_nonneg v) hL]

lemma a_log {x : ℝ} (hx : 1≤x) :
    a x*log (1+x) = log (1+x)-log 2 := by
  have h0 := (log_pos (by linarith : 1<1+x)).ne'
  unfold a; field_simp

lemma f_at_one {x : ℝ} (hx : 1≤x) :
    f x 1 = (1+x)*(log (1+x)-log 2) := by
  unfold f h
  simp only [log_one, mul_zero, sub_zero]
  rw [←a_log hx]; ring

lemma bridge_one {t x : ℝ} (ht : 1≤t) (htx : t+1≤x) :
    0 < bridge t x 1 := by
  let b := 1+t
  let v := (x-t)/b
  have hb : 2≤b := by dsimp [b]; linarith
  have hb0 : 0<b := by linarith
  have hv : 1/b≤v := (div_le_div_iff_of_pos_right hb0).2 (by linarith)
  have hv0 : 0<v := lt_of_lt_of_le (by positivity) hv
  have hy : 1+x=b*(1+v) := by dsimp [v,b]; field_simp
  have htb : 1+t=b := rfl
  have logy : log (1+x)=log b+log (1+v) := by rw [hy,log_mul hb0.ne' (by positivity)]
  have hgap : 2*gap t x 1=b*(2+v)-1 := by unfold gap; linear_combination hy+htb
  have Q : qnum t x 1 = (1+x)*(log b-log 2+log (1+v))-b*(log b-log 2) := by
    unfold qnum
    rw [f_at_one (by linarith),f_at_one ht,logy,htb]
    ring
  have P : qone t x 1=log (1+v) := by
    unfold qone ell
    simp only [log_one,sub_zero]
    rw [a_log (by linarith), a_log ht, logy, htb]
    ring
  have hi := initial_log_bound hb hv
  rw [log_div hb0.ne' (by norm_num)] at hi
  unfold bridge
  rw [Q,P,hy]
  have eqn : 2*(b*(1+v)*(b*(1+v)*(log b-log 2+log (1+v))-b*(log b-log 2))-
      2*gap t x 1^2*log (1+v)) =
      b^2*(2*(1+v)*v*(log b-log 2) -
        (2-v^2-2*(v+2)/b+1/b^2)*log (1+v)) := by
    have hd : gap t x 1=(b*(2+v)-1)/2 := by linear_combination hgap / 2
    rw [hd]; field_simp; ring
  have he := mul_pos (sq_pos_of_pos hb0) (sub_pos.mpr hi)
  rw [←eqn] at he
  exact pos_of_mul_pos_right he (by norm_num)

/-- The uniform strict analytic estimate, for arbitrary real head lengths separated by ≥ 1. -/
theorem sharp_secant_bound {t x w : ℝ} (ht : 1≤t) (htx : t+1≤x) (hw : 1≤w) :
    2*(gap t x w)^2*qone t x w < (w+x)*qnum t x w := by
  have hh := bridge_mono ht (by linarith : t<x) (left_mem_Ici : (1:ℝ) ∈ Ici 1) hw hw
  exact sub_pos.mp (lt_of_lt_of_le (bridge_one ht htx) hh)
end HeavyMono
