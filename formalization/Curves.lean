import Mono

noncomputable section
open Real Set
namespace HeavyMono

def aa (x : ℝ) := log 2 / ((1+x)*log (1+x)^2)
def ab (x : ℝ) := -log 2*(log (1+x)+2) / ((1+x)^2*log (1+x)^3)
def p (w x : ℝ) := x/ell x w
def pp (w x : ℝ) := (ell x w - x/(w+x))/(ell x w)^2
def ppp (w x : ℝ) := (2*x-(2*w+x)*ell x w)/((w+x)^2*(ell x w)^3)
def len (w x : ℝ) := w+x+log w*p w x

lemma log_lower {x w : ℝ} (hw : 0<w) (hx : 0≤x) :
    2*x ≤ (2*w+x)*ell x w := by
  let g := fun z : ℝ => ell z w - 2*z/(2*w+z)
  have D (z : ℝ) (hz : 0≤z) :
      HasDerivAt g (z^2/((w+z)*(2*w+z)^2)) z := by
    have y := (hasDerivAt_id z).const_add w
    have d := (hasDerivAt_id z).const_add (2*w)
    have h0 : 0<w+z := by linarith
    have hd : 0<2*w+z := by linarith
    convert (((y.log h0.ne').sub_const (log w)).sub
      (((hasDerivAt_id z).const_mul 2).div d hd.ne')) using 1
    dsimp; field_simp; ring
  have hm : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun z hz => (D z hz).continuousAt.continuousWithinAt
    · exact fun z hz => (D z (interior_subset hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      have hz' : 0≤z := interior_subset hz
      rw [(D z hz').deriv]; positivity
  have : 0≤g x := by
    have hz := hm (left_mem_Ici : (0:ℝ) ∈ Ici 0) hx hx
    simpa [g,ell] using hz
  have hl := (div_le_iff₀ (by linarith : 0<2*w+x)).mp (sub_nonneg.mp this)
  linarith only [hl, mul_comm (ell x w) (2*w+x)]

lemma a_d {x : ℝ} (hx : 1≤x) : HasDerivAt a (aa x) x := by
  have hg := (hasDerivAt_id x).const_add 1
  have hp : 0<1+x := by linarith
  have hl : 0<log (1+x) := log_pos (by linarith)
  have hh := (hasDerivAt_const x (log 2)).div (hg.log hp.ne') hl.ne'
  convert hh.const_sub 1 using 1
  dsimp [aa]; field_simp
lemma aa_d {x : ℝ} (hx : 1≤x) : HasDerivAt aa (ab x) x := by
  have hg := (hasDerivAt_id x).const_add 1
  have hp : 0<1+x := by linarith
  have hl : 0<log (1+x) := log_pos (by linarith)
  have den := hg.mul ((hg.log hp.ne').pow 2)
  convert (hasDerivAt_const x (log 2)).div den (mul_ne_zero hp.ne' (pow_ne_zero 2 hl.ne')) using 1
  dsimp [ab]; field_simp; ring
lemma h_dx {w x : ℝ} (hy : 0<w+x) :
    HasDerivAt (fun z => h z w) (1+log (w+x)) x := by
  have hg := (hasDerivAt_id x).const_add w
  convert (hg.mul (hg.log hy.ne')).sub_const (w*log w) using 1
  dsimp; field_simp; ring
lemma f_convex {w : ℝ} (hw : 1≤w) : ConvexOn ℝ (Ici 1) (fun x => f x w) := by
  let d := fun x => aa x*h x w + a x*(1+log (w+x))
  let dd := fun x => ab x*h x w + 2*aa x*(1+log (w+x))+a x/(w+x)
  have D (x : ℝ) (hx : 1≤x) : HasDerivAt (fun z => f z w) (d x) x :=
    (a_d hx).mul (h_dx (by linarith))
  have DD (x : ℝ) (hx : 1≤x) : HasDerivAt d (dd x) x := by
    have hp : 0<w+x := by linarith
    have hl := (((hasDerivAt_id x).const_add w).log hp.ne').const_add 1
    convert (((aa_d hx).mul (h_dx hp)).add ((a_d hx).mul hl)) using 1
    dsimp [dd]; ring
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 1)
    (fun x hx => (D x hx).continuousAt.continuousWithinAt)
    (fun x hx => (D x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => (DD x (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx'
  have hx : 1≤x := interior_subset hx'
  have hp : 0<w+x := by linarith
  have hx0 : 0<1+x := by linarith
  have hl : 0<log (1+x) := log_pos (by linarith)
  have lc : 0<log 2 := log_pos (by norm_num)
  have lab : ab x ≤ 0 := by unfold ab; apply div_nonpos_of_nonpos_of_nonneg <;> nlinarith [mul_pos lc (by linarith : 0<log (1+x)+2), mul_pos (sq_pos_of_pos hx0) (pow_pos hl 3)]
  have he : ell x w ≤ x/w := by simpa [ell] using ell_upper (by linarith : 0<w) hp
  have hg : h x w ≤ x*(1+log (w+x)) := by
    have hh := (le_div_iff₀ (by linarith : 0<w)).mp he
    unfold h; unfold ell at hh; nlinarith only [hh]
  have hs := log_lower (w:=1) (by norm_num) (by linarith : 0≤x)
  simp [ell] at hs
  have poscoef : 0≤2*aa x+x*ab x := by
    have E : 2*aa x+x*ab x=log 2*((2+x)*log (1+x)-2*x)/((1+x)^2*log (1+x)^3) := by
      dsimp [aa,ab]; field_simp; ring
    rw [E]
    apply div_nonneg (mul_nonneg lc.le (by nlinarith)) (by positivity)
  dsimp [dd]
  have z0 : 0 ≤ 1+log (w+x) := by linarith [log_nonneg (by linarith : 1≤w+x)]
  nlinarith only [mul_nonneg poscoef z0, mul_nonneg (neg_nonneg.mpr lab) (sub_nonneg.mpr hg),
    div_nonneg (a_nonneg hx) hp.le]

lemma ell_dx {w x : ℝ} (hy : 0<w+x) :
    HasDerivAt (fun z => ell z w) (1/(w+x)) x :=
  (((hasDerivAt_id x).const_add w).log hy.ne').sub_const _
lemma p_d {w x : ℝ} (hw : 1≤w) (hx : 1≤x) : HasDerivAt (p w) (pp w x) x := by
  have hp : 0<w+x := by linarith
  have hl := (ell_pos hw (by linarith : 0<x)).ne'
  convert (hasDerivAt_id x).div (ell_dx hp) hl using 1
  dsimp [pp]; ring
lemma pp_d {w x : ℝ} (hw : 1≤w) (hx : 1≤x) : HasDerivAt (pp w) (ppp w x) x := by
  have hp : 0<w+x := by linarith
  have hl := (ell_pos hw (by linarith : 0<x)).ne'
  have he := ell_dx hp
  have hg := (hasDerivAt_id x).const_add w
  convert (he.sub ((hasDerivAt_id x).div hg hp.ne')).div (he.pow 2) (pow_ne_zero 2 hl) using 1
  dsimp [ppp]; field_simp; ring
lemma len_d {w x : ℝ} (hw : 1≤w) (hx : 1≤x) :
    HasDerivAt (len w) (1+log w*pp w x) x :=
  ((hasDerivAt_id x).const_add w).add ((p_d hw hx).const_mul _)
lemma len_concave {w : ℝ} (hw : 1≤w) : ConcaveOn ℝ (Ici 1) (len w) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici 1)
    (fun x hx => (len_d hw hx).continuousAt.continuousWithinAt)
    (fun x hx => (len_d hw (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => (((pp_d hw (interior_subset hx)).const_mul (log w)).const_add 1).hasDerivWithinAt) ?_
  intro x hx'
  have hx : 1≤x := interior_subset hx'
  have he := ell_pos hw (by linarith : 0<x)
  have hl := log_lower (by linarith : 0<w) (by linarith : 0≤x)
  exact mul_nonpos_of_nonneg_of_nonpos (log_nonneg hw)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) (by positivity))
lemma len_mono {w : ℝ} (hw : 1≤w) : MonotoneOn (len w) (Ici 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
  · exact fun x hx => (len_d hw hx).continuousAt.continuousWithinAt
  · exact fun x hx => (len_d hw (interior_subset hx)).differentiableAt.differentiableWithinAt
  intro x hx'
  have hx : 1≤x := interior_subset hx'
  rw [(len_d hw hx).deriv]
  have hp : 0<w+x := by linarith
  have hh := ell_upper hp (by linarith : 0<w)
  have he : x/(w+x) ≤ ell x w := by
    unfold ell; convert neg_le_neg hh using 1 <;> ring
  have hr : 0≤pp w x := div_nonneg (sub_nonneg.mpr he) (sq_nonneg _)
  linarith [mul_nonneg (log_nonneg hw) hr]

lemma len_pos {w x : ℝ} (hw : 1≤w) (hx : 1≤x) : 0<len w x := by
  have he := ell_pos hw (by linarith : 0<x)
  have hp : 0<p w x := div_pos (by linarith) he
  unfold len; linarith [mul_nonneg (log_nonneg hw) hp.le]

/-- The ratio of the logarithmic-mean expression to w+x decreases with head size. -/
lemma len_over_y_anti {w : ℝ} (hw : 1≤w) :
    AntitoneOn (fun x => len w x/(w+x)) (Ici 1) := by
  have D (x : ℝ) (hx : 1≤x) := (len_d hw hx).div ((hasDerivAt_id x).const_add w) (by linarith : w+x≠0)
  apply antitoneOn_of_deriv_nonpos (convex_Ici 1)
  · exact fun x hx => (D x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (D x (interior_subset hx)).differentiableAt.differentiableWithinAt
  intro x hx'
  have hx : 1≤x := interior_subset hx'
  have hd := (D x hx).deriv
  simp only [id_eq] at hd
  rw [hd]
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  have hp : 0<w+x := by linarith
  have he := ell_pos hw (by linarith : 0<x)
  have hl := ell_upper (by linarith : 0<w) hp
  have hprod : ell x w*w ≤ x := (le_div_iff₀ (by linarith : 0<w)).mp (by simpa [ell] using hl)
  have key : pp w x*(w+x)-p w x = (w*ell x w-x)/(ell x w)^2 := by
    dsimp [pp,p]; field_simp; ring
  have kn : pp w x*(w+x)-p w x ≤ 0 := by rw [key]; apply div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _)
  dsimp [len]
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos (log_nonneg hw) kn]
end HeavyMono
