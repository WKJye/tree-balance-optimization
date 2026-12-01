import ExtensionExtremaBroom
import Mathlib.Data.Prod.Lex
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! E01. A variable heavy leaf against a fixed positive background. The
numerator is the true telescoping entropy of a broom and the denominator is
its actual sum of internal subtree masses. -/
noncomputable section
namespace ExtensionExtrema.HeavyLimit
open Real Filter WeightedBroom
open scoped Topology

/-- Remainder of h(W+s) at W after subtracting its tangent. -/
def err (W s : ℝ) := h (W+s)-h W-s*(log W+1)

theorem err_bounds {W s : ℝ} (hw : 0<W) (hs : 0≤s) :
    0≤err W s ∧ W*err W s≤s^2 := by
  have hws := add_pos_of_pos_of_nonneg hw hs
  have hpos := div_pos hws hw
  have a := log_le_sub_one_of_pos hpos
  have b := one_sub_inv_le_log_of_pos hpos
  rw [inv_div,log_div hws.ne' hw.ne'] at b
  rw [log_div hws.ne' hw.ne',le_sub_iff_add_le,le_div_iff₀ hw] at a
  have hh := mul_le_mul_of_nonneg_left b hws.le
  have hc : (W+s)*(W/(W+s))=W := by field_simp
  unfold err h
  constructor
  · nlinarith [hh,hc]
  · nlinarith [mul_le_mul_of_nonneg_right a hws.le]

private theorem mass_append (x y : List Weight) : mass (x++y)=mass x+mass y := by simp [mass]
private theorem h_append (x y : List Weight) : leavesH (x++y)=leavesH x+leavesH y := by simp [leavesH]

/-- The part of a fixed group's constant term that is independent of W. -/
def offset (l : List Weight) := mass l-leavesH l

private theorem heavy_ent (W : Weight) (l : List Weight) :
    ent (l++[W]) = mass l*log W.val+offset l+err W.val (mass l) := by
  rw [ent,mass_append,h_append]
  simp only [mass,leavesH,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,offset,err]
  rw [add_comm _ W.val]
  ring

/-- t is the number of binary handle vertices. The depth of the heavy leaf
is t+1 and the remaining length of the head background is l.length-t. -/
def arity (l : List Weight) (t : ℕ) := l.length-t+1
def L (l : List Weight) (t : ℕ) :=
  (mass l-mass (l.drop t))/log 2+mass (l.drop t)/log (arity l t)
def C (l : List Weight) (t : ℕ) :=
  (offset l-offset (l.drop t))/log 2+offset (l.drop t)/log (arity l t)

theorem exact_numerator (l : List Weight) {t : ℕ} (ht : t≤l.length) (W : Weight) :
    num (arity l t) t (l++[W]) = L l t*log W.val+C l t+
      ((err W.val (mass l)-err W.val (mass (l.drop t)))/log 2+
        err W.val (mass (l.drop t))/log (arity l t)) := by
  have d : (l++[W]).drop t=l.drop t++[W] := by rw [List.drop_append_of_le_length ht]
  simp only [num,d,heavy_ent,L,C]
  ring

private theorem den_append (l : List Weight) {t : ℕ} (ht : t≤l.length) (W : Weight) :
    den t (l++[W])=((t:ℝ)+1)*W.val+den t l := by
  induction t generalizing l with
  | zero => simp [den,mass_append,mass,add_comm]
  | succ t ih =>
    cases l with
    | nil => simp at ht
    | cons a l =>
      have h := ih l (by simpa using ht)
      simp only [List.cons_append,den,mass_cons,h,mass_append,Nat.cast_succ]
      simp [mass]; ring

private theorem mass_drop_le (l : List Weight) (t : ℕ) : mass (l.drop t)≤mass l := by
  have h := mass_append (l.take t) (l.drop t)
  rw [List.take_append_drop] at h
  linarith [mass_nonneg (l.take t)]

private theorem arity_pos (l : List Weight) {t : ℕ} (ht : t<l.length) :
    0 < log (arity l t) := by
  apply log_pos
  exact_mod_cast (show 1<arity l t by unfold arity; omega)

private theorem slope_pos (l : List Weight) {t : ℕ} (ht : t<l.length) : 0<L l t := by
  have e : l.drop t ≠ [] := by simpa using ht
  exact add_pos_of_nonneg_of_pos
    (div_nonneg (sub_nonneg.mpr (mass_drop_le _ _)) (log_pos (by norm_num)).le)
    (div_pos (mass_pos_of_ne_nil e) (arity_pos l ht))

private theorem additional_depth (l : List Weight) (t : ℕ) (ht : t<l.length) :
    den (t+1) l=den t l+mass (l.drop (t+1)) := by
  induction t generalizing l with
  | zero => cases l with
            | nil => simp at ht
            | cons a l => rfl
  | succ t ih =>
    cases l with
    | nil => simp at ht
    | cons a l =>
      have h := ih l (by simpa using ht)
      change mass (a::l)+den (t+1) l=(mass (a::l)+den t l)+mass (l.drop (t+1))
      rw [h,add_assoc]

private theorem next_suffix (l : List Weight) (t : ℕ) (ht : t<l.length) :
    ((t:ℝ)+1)*mass (l.drop (t+1)) < den t l := by
  induction t generalizing l with
  | zero =>
    cases l with
    | nil => simp at ht
    | cons a l => simp [den,mass_cons,a.property]
  | succ t ih =>
    cases l with
    | nil => simp at ht
    | cons a l =>
      have h := ih l (by simpa using ht)
      simp only [List.drop_succ_cons,den,mass_cons,Nat.cast_succ]
      nlinarith [mass_drop_le l (t+1),a.property]

def meanDepth (l : List Weight) (t : ℕ) := den t l/((t:ℝ)+1)

/-- After both leading coefficients tie the larger head wins: its normalized
background depth is strictly larger. The first positive handle leaf supplies strictness. -/
theorem meanDepth_strict (l : List Weight) {i j : ℕ} (hij : i<j) (hj : j≤l.length) :
    meanDepth l j<meanDepth l i := by
  have step (t : ℕ) (ht : t<l.length) : meanDepth l (t+1)<meanDepth l t := by
    unfold meanDepth
    rw [div_lt_div_iff₀ (by positivity) (by positivity),additional_depth l t ht,Nat.cast_succ]
    nlinarith [next_suffix l t ht]
  induction j with
  | zero => omega
  | succ j ih =>
    have hs := step j (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | rfl
    · exact hs.trans (ih h (by omega))
    · exact hs

/-- A numerator normalized by heavy-leaf depth. Its O(1/W) error carries a
uniform bound, which remains relevant if its first two asymptotic coefficients tie. -/
structure Curve where
  slope : ℝ
  constant : ℝ
  depth : ℝ
  bound : ℝ
  normalized : ℝ → ℝ
  slope_pos : 0<slope
  depth_nonneg : 0≤depth
  estimate : ∀ W : ℝ, 0<W → |W*(normalized W-slope*log W-constant)|≤bound

def Curve.value (a : Curve) (W : ℝ) := a.normalized W/(W+a.depth)

def errorTerm (l : List Weight) (t : ℕ) (W : ℝ) :=
  (err W (mass l)-err W (mass (l.drop t)))/log 2+err W (mass (l.drop t))/log (arity l t)

private def boundTerm (l : List Weight) (t : ℕ) :=
  ((mass l)^2+(mass (l.drop t))^2)/log 2+(mass (l.drop t))^2/log (arity l t)

private theorem bound_term (l : List Weight) {t : ℕ} (ht : t<l.length) {W : ℝ} (hw : 0<W) :
    |W*errorTerm l t W|≤boundTerm l t := by
  have a := err_bounds hw (mass_nonneg l)
  have b := err_bounds hw (mass_nonneg (l.drop t))
  have h2 : 0<log (2:ℝ) := log_pos (by norm_num)
  have hk := arity_pos l ht
  have A : |W*err W (mass l)|≤(mass l)^2 := by simpa [abs_of_nonneg (mul_nonneg hw.le a.1)] using a.2
  have B : |W*err W (mass (l.drop t))|≤(mass (l.drop t))^2 := by
    simpa [abs_of_nonneg (mul_nonneg hw.le b.1)] using b.2
  unfold errorTerm boundTerm
  rw [mul_add,mul_div_assoc',mul_div_assoc',mul_sub]
  apply (abs_add_le ..).trans
  rw [abs_div,abs_of_pos h2,abs_div,abs_of_pos hk]
  exact add_le_add (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add A B)) h2.le)
    (div_le_div_of_nonneg_right B hk.le)

def candidate (l : List Weight) (i : Fin l.length) : Curve where
  slope := L l i / ((i:ℝ)+1)
  constant := C l i / ((i:ℝ)+1)
  depth := meanDepth l i
  bound := boundTerm l i/((i:ℝ)+1)
  normalized W := (L l i*log W+C l i+errorTerm l i W)/((i:ℝ)+1)
  slope_pos := div_pos (slope_pos l i.isLt) (by positivity)
  depth_nonneg := div_nonneg (den_nonneg _ _) (by positivity)
  estimate W hw := by
    have hD : 0 < (i:ℝ)+1 := by positivity
    have e : W*((L l i*log W+C l i+errorTerm l i W)/((i:ℝ)+1)-
        L l i/((i:ℝ)+1)*log W-C l i/((i:ℝ)+1))=W*errorTerm l i W/((i:ℝ)+1) := by ring
    rw [e,abs_div,abs_of_pos hD]
    exact div_le_div_of_nonneg_right (bound_term l i.isLt hw) hD.le

theorem candidate_value (l : List Weight) (i : Fin l.length) (W : Weight) :
    (candidate l i).value W.val = nodeNum i (l++[W])/den i (l++[W]) := by
  have len : (l++[W]).length=i.val+arity l i := by
    simp [arity]; omega
  rw [telescope _ _ _ len,exact_numerator l i.isLt.le,den_append l i.isLt.le]
  have hD : (i:ℝ)+1≠0 := by positivity
  have hB : 0<((i:ℝ)+1)*W.val+den i l := add_pos_of_pos_of_nonneg (mul_pos (by positivity) W.property) (den_nonneg _ _)
  let N := L l i*log W.val+C l i+errorTerm l i W.val
  let d := (i:ℝ)+1
  change (N/d)/(W.val+den i l/d)=N/(d*W.val+den i l)
  rw [div_div]
  congr 1
  rw [mul_add]
  congr 1
  field_simp [show d≠0 from hD]

private theorem scale_order (p q r s : ℝ)
    (h : 0<p ∨ (p=0 ∧ 0<q) ∨ (p=0 ∧ q=0 ∧ 0<r)) :
    ∀ᶠ W : ℝ in atTop, 0 < (p*log W+q)*W+r*log W+s := by
  have small : Tendsto (fun W : ℝ => (r*log W+s)/W) atTop (𝓝 0) := by
    have e : Tendsto (fun W : ℝ => log W/W) atTop (𝓝 0) := by
      simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have z := ((tendsto_const_nhds (x:=r)).mul e).add
      ((tendsto_const_nhds (x:=s)).div_atTop tendsto_id)
    simpa [add_div,mul_div_assoc] using z
  rcases h with hp | ⟨rfl,hq⟩ | ⟨rfl,rfl,hr⟩
  · filter_upwards [eventually_gt_atTop (0:ℝ),
      (tendsto_atTop.1 tendsto_log_atTop) ((2-q)/p),small.eventually_const_lt (by norm_num : (-1:ℝ)<0)] with W hw hlog he
    have x := (div_le_iff₀ hp).mp hlog
    have y := (lt_div_iff₀ hw).mp he
    nlinarith [mul_nonneg (show 0≤p*log W+q-2 by linarith) hw.le]
  · filter_upwards [eventually_gt_atTop (0:ℝ),small.eventually_const_lt (by linarith : -q<0)] with W hw he
    have y := (lt_div_iff₀ hw).mp he
    linarith
  · filter_upwards [(tendsto_atTop.1 tendsto_log_atTop) ((1-s)/r)] with W hW
    have x := (div_le_iff₀ hr).mp hW
    linarith

private theorem approx_cross (a : Curve) {W c : ℝ} (hw : 0<W) (hc : 0≤c) (h : c≤W) :
    |(a.normalized W-a.slope*log W-a.constant)*(W+c)| ≤ 2*a.bound := by
  let e := a.normalized W-a.slope*log W-a.constant
  have hu := a.estimate W hw
  change |W*e|≤a.bound at hu
  change |e*(W+c)|≤_
  rw [abs_mul,abs_of_pos (add_pos_of_pos_of_nonneg hw hc)]
  rw [abs_mul,abs_of_pos hw] at hu
  nlinarith [mul_nonneg (abs_nonneg e) (sub_nonneg.mpr h)]

/-- Lexicographic comparison, including the third-order denominator tie break. -/
theorem eventually_less (a b : Curve)
    (h : a.slope<b.slope ∨ (a.slope=b.slope ∧ a.constant<b.constant) ∨
      (a.slope=b.slope ∧ a.constant=b.constant ∧ b.depth<a.depth)) :
    ∀ᶠ W : ℝ in atTop, a.value W < b.value W := by
  let p := b.slope-a.slope
  let q := b.constant-a.constant
  let r := b.slope*a.depth-a.slope*b.depth
  let s := b.constant*a.depth-a.constant*b.depth-2*a.bound-2*b.bound
  have key : 0<p ∨ (p=0 ∧ 0<q) ∨ (p=0 ∧ q=0 ∧ 0<r) := by
    rcases h with h | ⟨h,k⟩ | ⟨h,k,v⟩
    · exact Or.inl (sub_pos.mpr h)
    · exact Or.inr (.inl ⟨by simp [p,h],sub_pos.mpr k⟩)
    · refine Or.inr (.inr ⟨by simp [p,h],by simp [q,k],?_⟩)
      dsimp [r]; rw [h]; exact sub_pos.mpr (mul_lt_mul_of_pos_left v b.slope_pos)
  filter_upwards [scale_order p q r s key,eventually_gt_atTop (0:ℝ),eventually_ge_atTop a.depth,
    eventually_ge_atTop b.depth] with W h hw ha hb
  have A := (abs_le.mp (approx_cross a hw b.depth_nonneg hb)).2
  have B := (abs_le.mp (approx_cross b hw a.depth_nonneg ha)).1
  dsimp [p,q,r,s] at h
  unfold Curve.value
  rw [div_lt_div_iff₀ (add_pos_of_pos_of_nonneg hw a.depth_nonneg) (add_pos_of_pos_of_nonneg hw b.depth_nonneg)]
  linarith only [h,A,B]

private theorem depth_step (l : List Weight) {t : ℕ} (ht : t<l.length) :
    meanDepth l (t+1)<meanDepth l t := by
  unfold meanDepth
  rw [additional_depth l t ht,div_lt_div_iff₀ (by positivity) (by positivity),Nat.cast_add,Nat.cast_one]
  nlinarith [next_suffix l t ht]

theorem depth_decreases (l : List Weight) {i j : ℕ} (hj : j<l.length) (hij : i<j) :
    meanDepth l j<meanDepth l i := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h := depth_step l (t:=j) (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h' | rfl
    · exact h.trans (ih (by omega) h')
    · exact h

/-- The third key is handle length. It increases exactly as the number of
background leaves in the head decreases. -/
def key (l : List Weight) (i : Fin l.length) : ℝ ×ₗ (ℝ ×ₗ ℕ) :=
  toLex ((candidate l i).slope,toLex ((candidate l i).constant,i.val))

private theorem key_injective (l : List Weight) : Function.Injective (key l) := by
  intro a b h
  exact Fin.ext (congrArg (fun x : ℝ ×ₗ (ℝ ×ₗ ℕ) => (ofLex (ofLex x).2).2) h)

theorem key_winner (l : List Weight) (hl : l≠[]) :
    ∃! i : Fin l.length, ∀ j, i≠j → key l i<key l j := by
  have he : 0<l.length := List.length_pos_iff.mpr hl
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image (key l)
    ⟨(⟨0,he⟩ : Fin l.length),Finset.mem_univ _⟩
  have win j (h : i≠j) := lt_of_le_of_ne (hi j (Finset.mem_univ _)) (fun e => h (key_injective l e))
  exact ⟨i,win,fun j hj => by by_contra h; exact (win j (Ne.symm h)).asymm (hj i h)⟩

theorem key_eventual (l : List Weight) {i j : Fin l.length} (h : key l i<key l j) :
    ∀ᶠ W : ℝ in atTop, (candidate l i).value W<(candidate l j).value W := by
  simp only [key,Prod.Lex.toLex_lt_toLex] at h
  apply eventually_less
  rcases h with a | ⟨e,k | ⟨f,g⟩⟩
  · exact Or.inl a
  · exact Or.inr (.inl ⟨e,k⟩)
  · exact Or.inr (.inr ⟨e,f,depth_decreases l j.isLt g⟩)

/-- One finite threshold works simultaneously for all other head lengths. -/
theorem uniform_threshold (l : List Weight) {i : Fin l.length}
    (h : ∀ j, i≠j → key l i<key l j) :
    ∃ W₀ : ℝ, ∀ W : Weight, W₀<W.val → ∀ j : Fin l.length, j≠i →
      nodeNum i (l++[W])/den i (l++[W]) < nodeNum j (l++[W])/den j (l++[W]) := by
  have ev (j : Fin l.length) : ∀ᶠ W : ℝ in atTop, j≠i →
      (candidate l i).value W < (candidate l j).value W := by
    by_cases e : j=i
    · exact Filter.Eventually.of_forall (fun _ g => (g e).elim)
    · exact (key_eventual l (h j (Ne.symm e))).mono (fun _ hh _ => hh)
  obtain ⟨w,hw⟩ := eventually_atTop.mp (Filter.eventually_all.mpr ev)
  exact ⟨w,fun W hW j hj => by simpa only [candidate_value] using hw W.val hW.le j hj⟩

open Exchange
/-- On a broom this is the degree of the terminal star, irrespective of the
orientations of the binary handle. -/
def headLength : Tree → ℕ
  | .leaf _ => 1
  | .branch 0 a b _ => max 2 (max (headLength a) (headLength b))
  | .branch (k+1) _ _ _ => k+3

def inventory (l : List Weight) : Multiset ℝ := l.map Subtype.val

private structure Reads (t : Tree) (j : ℕ) (l : List Weight) : Prop where
  len : j+2≤l.length
  top : l.length=j+headLength t
  leaves : t.leaves=inventory l
  mass : t.mass=WeightedBroom.mass l
  num : t.num=nodeNum j l
  den : t.den=WeightedBroom.den j l

private theorem star_reads (k : ℕ) (a b : Weight) (g : Fin k → Weight) :
    Reads (.branch k (.leaf a) (.leaf b) (fun i => .leaf (g i))) 0 (a::b::List.ofFn g) := by
  have vals (q : List ℝ) : (q.map fun z => ({z} : Multiset ℝ)).sum = (q : Multiset ℝ) := by
    induction q with
    | nil => rfl
    | cons z q ih => simp [ih,Multiset.cons_coe]
  have ee := vals ((List.ofFn g).map Subtype.val)
  simp only [List.map_map,List.map_ofFn,Function.comp_def,Fin.sum_ofFn] at ee
  have hd : headLength (Tree.branch k (.leaf a) (.leaf b) (fun i => .leaf (g i)))=k+2 := by
    cases k <;> rfl
  have hm : mass (a::b::List.ofFn g)=a.val+b.val+∑ i, (g i).val := by
    simp [mass,List.map_ofFn,Function.comp_def,Fin.sum_ofFn,add_assoc]
  have hh : leavesH (a::b::List.ofFn g)=h a.val+h b.val+∑ i,h (g i).val := by
    simp [leavesH,List.map_ofFn,Function.comp_def,Fin.sum_ofFn,add_assoc]
  refine ⟨by simp,by simp [hd],?_,?_,?_,?_⟩
  · simp [inventory,Tree.leaves,ee,←Multiset.cons_coe,Multiset.singleton_add,add_assoc,List.map_ofFn,
      Function.comp_def]
  · simp [Tree.mass,hm]
  · simp only [Tree.num,Tree.mass,hm,nodeNum,ent,hh,List.length_cons,List.length_ofFn,
      Nat.cast_add,Nat.cast_one,Finset.sum_const_zero,add_zero]
    congr 1 <;> ring_nf
  · simp [Tree.den,Tree.mass,WeightedBroom.den,hm]

private theorem tip_of_leaf {t : Tree} (h : t.IsLeaf) : ∃ a, t=.leaf a := by
  cases t with
  | leaf w => exact ⟨w,rfl⟩
  | branch => contradiction

private theorem read_star (k : ℕ) (a b : Tree) (f : Fin k → Tree)
    (ha : a.IsLeaf) (hb : b.IsLeaf) (hf : ∀ i, (f i).IsLeaf) :
    ∃ l, Reads (.branch k a b f) 0 l := by
  obtain ⟨a,rfl⟩ := tip_of_leaf ha
  obtain ⟨b,rfl⟩ := tip_of_leaf hb
  choose w hw using fun i => tip_of_leaf (hf i)
  rw [show f=(fun i => .leaf (w i)) from funext hw]
  exact ⟨_,star_reads k a b w⟩

private theorem add_tip {t : Tree} {j : ℕ} {l : List Weight} (h : Reads t j l)
    (a : Weight) (f : Fin 0 → Tree) :
    Reads (.branch 0 (.leaf a) t f) (j+1) (a::l) ∧
    Reads (.branch 0 t (.leaf a) f) (j+1) (a::l) := by
  have hh : 2≤headLength t := by have := h.top; have := h.len; omega
  have lh : headLength (.branch 0 (.leaf a) t f)=headLength t := by simp [headLength, max_eq_right hh]; omega
  have rh : headLength (.branch 0 t (.leaf a) f)=headLength t := by simp [headLength, max_eq_right hh]; omega
  have hlen := h.len
  constructor <;> refine ⟨by simp; omega,by simp [lh,rh,h.top]; omega,?_,?_,?_,?_⟩ <;>
    simp [inventory,Tree.leaves,Tree.mass,Tree.den,Tree.num,h.leaves,h.mass,h.den,h.num,
      nodeNum,WeightedBroom.den,mass_cons,Nat.cast_zero,add_comm,add_assoc,←Multiset.cons_coe,←Multiset.singleton_add]
  ring

private theorem read_broom {t : Tree} (hs : t.BroomShape) (hi : ¬t.IsLeaf) :
    ∃ j l, Reads t j l := by
  induction t with
  | leaf w => exact (hi trivial).elim
  | branch k a b f ia ib _ =>
    cases k with
    | zero =>
      rcases hs with ⟨ha,sb⟩ | ⟨sa,hb⟩
      · by_cases hb : b.IsLeaf
        · exact ⟨0,read_star 0 a b f ha hb (fun i => i.elim0)⟩
        · obtain ⟨w,rfl⟩ := tip_of_leaf ha
          obtain ⟨j,l,hl⟩ := ib sb hb
          exact ⟨j+1,w::l,(add_tip hl w f).1⟩
      · by_cases ha : a.IsLeaf
        · exact ⟨0,read_star 0 a b f ha hb (fun i => i.elim0)⟩
        · obtain ⟨w,rfl⟩ := tip_of_leaf hb
          obtain ⟨j,l,hl⟩ := ia sa ha
          exact ⟨j+1,w::l,(add_tip hl w f).2⟩
    | succ k => exact ⟨0,read_star _ a b f hs.1 hs.2.1 hs.2.2⟩

/-- Realize a handle of j leaves followed by the terminal star. -/
def build : ℕ → List Weight → Tree
  | 0, a::b::l => .branch l.length (.leaf a) (.leaf b) (fun i => .leaf (l.get i))
  | j+1, a::l => .branch 0 (.leaf a) (build j l) Fin.elim0
  | _, _ => .leaf ⟨1,by norm_num⟩

private theorem read_built (j : ℕ) (l : List Weight) (hlen : j+2≤l.length) : Reads (build j l) j l := by
  induction j generalizing l with
  | zero =>
    obtain ⟨a,b,L,rfl⟩ : ∃ a b L, l=a::b::L := by
      cases l with
      | nil => simp at hlen
      | cons a l => cases l <;> simp_all
    simpa [build] using star_reads L.length a b L.get
  | succ j ih =>
    cases l with
    | nil => simp at hlen
    | cons a l => exact (add_tip (ih l (by simpa using hlen)) a _).1

private theorem member_le_mass (l : List Weight) {w : Weight} (hw : w∈l) : w.val≤mass l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rcases List.mem_cons.mp hw with rfl | hw
    · exact le_add_of_nonneg_right (mass_nonneg l)
    · exact (ih hw).trans (le_add_of_nonneg_left a.property.le)

private theorem perm_of_inventory {l L : List Weight} (he : inventory l=inventory L) : l.Perm L := by
  apply Multiset.coe_eq_coe.mp
  apply Multiset.map_injective (f:=Subtype.val) Subtype.val_injective
  exact he

/-- Every minimizing tree on this inventory has a handle length in the
candidate table; at that length the sorted row attains at most its score. -/
private theorem read_minimum (l : List Weight) (W : Weight) (hL : (l++[W]).Sorted (·≤·))
    (hl : l≠[]) (t : Tree) (hi : t.leaves=inventory (l++[W]))
    (hm : ∀ v : Tree, v.leaves=t.leaves → t.score≤v.score) :
    ∃ j : Fin l.length, headLength t=arity l j ∧
      nodeNum j (l++[W])/den j (l++[W])≤t.score := by
  have hb := Tree.every_minimum_is_broom t hm
  have ne : ¬t.IsLeaf := by
    intro he
    obtain ⟨w,rfl⟩ := tip_of_leaf he
    have e := congrArg Multiset.card hi
    simp [Tree.leaves,inventory] at e
    exact hl e
  obtain ⟨j,word,hj⟩ := read_broom hb ne
  have p := perm_of_inventory (hj.leaves.symm.trans hi)
  have len := p.length_eq
  simp only [List.length_append,List.length_singleton] at len
  have depth := hj.len
  have jlt : j<l.length := by omega
  let r : Fin l.length := ⟨j,jlt⟩
  have top := hj.top
  have ar : headLength t=arity l r := by dsimp [r,arity]; omega
  have hd : 2≤headLength t := by omega
  have hsort := nodeScore_sorted_optimal hd (show (l++[W]).length=j+headLength t from p.length_eq ▸ top) p
  rw [hL.insertionSort_eq] at hsort
  exact ⟨r,ar,by simpa only [Tree.score,hj.num,hj.den] using hsort⟩

/-- Global E01 heavy-leaf theorem. The lexicographic key depends only on the
background. For every W past one common threshold the corresponding explicit
broom wins over all trees, and all global minimizers are ordered brooms with
exactly its head length. -/
theorem global_heavy_limit (l : List Weight) (hl : l≠[]) (hs : l.Sorted (·≤·)) :
    ∃ i : Fin l.length, (∀ j, i≠j → key l i<key l j) ∧
      ∃ W₀ : ℝ, ∀ W : Weight, W₀<W.val →
        let L := l++[W]
        let b := build i L
        b.leaves=inventory L ∧
        (∀ t : Tree, t.leaves=inventory L → b.score≤t.score) ∧
        (∀ t : Tree, t.leaves=inventory L →
          (∀ u : Tree, u.leaves=t.leaves → t.score≤u.score) →
          t.OrderedBroom ∧ headLength t=arity l i) := by
  obtain ⟨i,win,_⟩ := key_winner l hl
  obtain ⟨w₀,beyond⟩ := uniform_threshold l win
  refine ⟨i,win,max w₀ (mass l),?_⟩
  intro W hw
  have wLarge := (le_max_left w₀ (mass l)).trans_lt hw
  have hL : (l++[W]).Sorted (·≤·) := by
    apply List.pairwise_append.mpr
    refine ⟨hs,by simp,?_⟩
    intro x hx y hy
    obtain rfl := List.mem_singleton.mp hy
    exact (member_le_mass l hx).trans ((le_max_right w₀ (mass l)).trans_lt hw).le
  let b := build i (l++[W])
  have read := read_built i.val (l++[W]) (by simp; omega)
  have hb : b.leaves=inventory (l++[W]) := read.leaves
  have sb : b.score=nodeNum i (l++[W])/den i (l++[W]) := by
    exact congrArg₂ (·/·) read.num read.den
  have common (t : Tree) (inv : t.leaves=inventory (l++[W]))
      (mg : ∀ u : Tree, u.leaves=t.leaves → t.score≤u.score) :
      b.score≤t.score ∧ headLength t=arity l i := by
    obtain ⟨j,hj,le⟩ := read_minimum l W hL hl t inv mg
    have he : j=i := by
      by_contra neq
      have h := beyond W wLarge j neq
      have g := mg b (hb.trans inv.symm)
      rw [sb] at g
      linarith
    subst j
    exact ⟨sb.trans_le le,hj⟩
  refine ⟨hb,?_,?_⟩
  · intro t inv
    obtain ⟨u,ui,_,hm⟩ := Tree.exists_ordered_minimum t
    exact (common u (ui.trans inv) (fun v hv => hm v (hv.trans ui))).1.trans (hm t rfl)
  · intro t hi hm
    exact ⟨Tree.every_minimum_is_ordered_broom t hm,(common t hi hm).2⟩

end ExtensionExtrema.HeavyLimit
