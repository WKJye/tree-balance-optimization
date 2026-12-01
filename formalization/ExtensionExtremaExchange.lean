import WeightedBroom
import Curves
import Broom.Entropy
import JumpCurvature
import Mathlib.Data.List.OfFn

/-! Two-level subtree exchanges for E01. Every branch has two named children
and a finite family of any number of further children. This represents all
allowed arities; the ordering only distinguishes the two blocks to be exchanged. -/
noncomputable section
namespace ExtensionExtrema.Exchange
open WeightedBroom Real

inductive Tree where
  | leaf (w : Weight)
  | branch (k : ℕ) (a b : Tree) (rest : Fin k → Tree)

namespace Tree

def mass : Tree → ℝ
  | .leaf w => w.val
  | .branch _ a b f => a.mass+b.mass+∑ i, (f i).mass

def leaves : Tree → Multiset ℝ
  | .leaf w => {w.val}
  | .branch _ a b f => a.leaves+b.leaves+∑ i, (f i).leaves

def den : Tree → ℝ
  | .leaf _ => 0
  | .branch k a b f => (branch k a b f).mass+a.den+b.den+∑ i, (f i).den

def num : Tree → ℝ
  | .leaf _ => 0
  | .branch k a b f => (h (branch k a b f).mass - h a.mass - h b.mass -
      ∑ i, h (f i).mass) / log (k+2 : ℝ) + a.num+b.num+∑ i, (f i).num

def score (s : Tree) := s.num/s.den

theorem mass_pos (t : Tree) : 0 < t.mass := by
  induction t with
  | leaf w => exact w.property
  | branch k a b f ha hb hf =>
    exact add_pos_of_pos_of_nonneg (add_pos ha hb) (Finset.sum_nonneg fun i _ => (hf i).le)

theorem den_nonneg (t : Tree) : 0 ≤ t.den := by
  induction t with
  | leaf w => exact le_rfl
  | branch k a b f ha hb hf =>
    exact add_nonneg (add_nonneg (add_nonneg (mass_pos _).le ha) hb) (Finset.sum_nonneg fun i _ => hf i)

theorem branch_den_pos (k : ℕ) (a b : Tree) (f : Fin k → Tree) :
    0 < (branch k a b f).den :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (mass_pos _) a.den_nonneg) b.den_nonneg) (Finset.sum_nonneg fun i _ => (f i).den_nonneg)

private theorem gain_pos (k : ℕ) (a b : Tree) (f : Fin k → Tree) :
    0 < h (branch k a b f).mass - h a.mass - h b.mass - ∑ i, h (f i).mass := by
  let L : List Weight := List.ofFn fun i : Fin k => (⟨(f i).mass,(f i).mass_pos⟩ : Weight)
  have aux (g : Fin k → ℝ) : (List.ofFn g).sum = ∑ i, g i := Fin.sum_ofFn g
  have hm : WeightedBroom.mass L = ∑ i, (f i).mass := by
    simp only [WeightedBroom.mass, L, List.map_ofFn, Function.comp_def]; apply aux
  have hh : leavesH L = ∑ i, h (f i).mass := by
    simp only [leavesH, L, List.map_ofFn, Function.comp_def]; apply aux
  obtain hg := ent_pos (l := (⟨a.mass,a.mass_pos⟩ : Weight)::⟨b.mass,b.mass_pos⟩::L) (by simp)
  simp only [ent, mass_cons, leavesH_cons, hm, hh] at hg
  change 0 < h (a.mass+b.mass+_) - h a.mass - h b.mass - _
  rw [add_assoc]
  linarith

theorem num_nonneg (t : Tree) : 0 ≤ t.num := by
  induction t with
  | leaf w => exact le_rfl
  | branch k a b f ha hb hf =>
    apply add_nonneg _ (Finset.sum_nonneg fun i _ => hf i)
    apply add_nonneg _ hb
    apply add_nonneg _ ha
    exact div_nonneg (gain_pos k a b f).le (log_pos (by linarith [Nat.cast_nonneg (α:=ℝ) k] : (1:ℝ) < ↑k+2)).le

theorem branch_num_pos (k : ℕ) (a b : Tree) (f : Fin k → Tree) :
    0 < (branch k a b f).num := by
  apply add_pos_of_pos_of_nonneg _ (Finset.sum_nonneg fun i _ => (f i).num_nonneg)
  apply add_pos_of_pos_of_nonneg _ b.num_nonneg
  apply add_pos_of_pos_of_nonneg _ a.num_nonneg
  exact div_pos (gain_pos k a b f) (log_pos (by linarith [Nat.cast_nonneg (α:=ℝ) k] : (1:ℝ) < ↑k+2))

/-- The child y of the lower branch is exchanged with the upper child x. -/
def twoLevel (p q : ℕ) (x y z : Tree) (top : Fin p → Tree) (bottom : Fin q → Tree) :=
  branch p x (branch q y z bottom) top

theorem exchange_leaves (p q : ℕ) (x y z : Tree) (top : Fin p → Tree) (bottom : Fin q → Tree) :
    (twoLevel p q y x z top bottom).leaves = (twoLevel p q x y z top bottom).leaves := by
  simp only [twoLevel, leaves]; abel

theorem exchange_mass (p q : ℕ) (x y z : Tree) (top : Fin p → Tree) (bottom : Fin q → Tree) :
    (twoLevel p q y x z top bottom).mass = (twoLevel p q x y z top bottom).mass := by
  simp only [twoLevel, mass]; ring

theorem exchange_den (p q : ℕ) (x y z : Tree) (top : Fin p → Tree) (bottom : Fin q → Tree) :
    (twoLevel p q y x z top bottom).den - (twoLevel p q x y z top bottom).den =
      x.mass-y.mass := by
  simp only [twoLevel, den, mass]; ring

theorem exchange_num (p q : ℕ) (x y z : Tree) (top : Fin p → Tree) (bottom : Fin q → Tree) :
    let s := z.mass+∑ i, (bottom i).mass
    (twoLevel p q y x z top bottom).num - (twoLevel p q x y z top bottom).num =
      ((log (q+2 : ℝ))⁻¹-(log (p+2 : ℝ))⁻¹) *
      ((h (x.mass+s)-h x.mass)-(h (y.mass+s)-h y.mass)) := by
  dsimp only
  have hm := exchange_mass p q x y z top bottom
  unfold twoLevel at hm ⊢
  simp only [num, hm, div_eq_mul_inv]
  simp only [mass, add_assoc]
  ring

theorem exchange_num_nonpos {p q : ℕ} (hpq : p ≤ q)
    (x y z : Tree) (top : Fin p → Tree) (bottom : Fin q → Tree) (hxy : y.mass ≤ x.mass) :
    (twoLevel p q y x z top bottom).num ≤ (twoLevel p q x y z top bottom).num := by
  apply sub_nonpos.mp
  rw [exchange_num]
  apply mul_nonpos_of_nonpos_of_nonneg
  · apply sub_nonpos.mpr
    apply inv_anti₀ (log_pos (by linarith [Nat.cast_nonneg (α:=ℝ) p] : (1:ℝ) < ↑p+2))
    exact log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hpq 2)
  · apply sub_nonneg.mpr
    apply shift_mono _ _ y.mass_pos x.mass_pos hxy
    exact add_nonneg z.mass_pos.le (Finset.sum_nonneg fun i _ => (bottom i).mass_pos.le)

/-- Hole embeddings have the hole as first child at each ancestor. Since
sibling order is arbitrary, ancestors can be oriented along any chosen path. -/
inductive Context where
  | hole
  | above (c : Context) (k : ℕ) (sibling : Tree) (rest : Fin k → Tree)

def Context.fill : Context → Tree → Tree
  | .hole, t => t
  | .above c k s f, t => branch k (c.fill t) s f

theorem Context.lift {t u : Tree} (c : Context) (hm : t.mass = u.mass) :
    (c.fill t).mass = (c.fill u).mass ∧
    (c.fill t).num - (c.fill u).num = t.num-u.num ∧
    (c.fill t).den - (c.fill u).den = t.den-u.den := by
  induction c with
  | hole => exact ⟨hm,rfl,rfl⟩
  | above c k s f ih =>
    simp only [Context.fill, num, den, mass, ih.1]
    exact ⟨trivial, by linarith [ih.2.1], by linarith [ih.2.2]⟩

theorem Context.leaves_eq {t u : Tree} (c : Context) (he : t.leaves = u.leaves) :
    (c.fill t).leaves = (c.fill u).leaves := by
  induction c with
  | hole => exact he
  | above c k s f ih => simp only [Context.fill, leaves, ih]

private theorem Context.pos {t : Tree} (c : Context) (hn : 0 < t.num) (hd : 0 < t.den) :
    0 < (c.fill t).num ∧ 0 < (c.fill t).den := by
  cases c with
  | hole => exact ⟨hn,hd⟩
  | above => exact ⟨branch_num_pos _ _ _ _, branch_den_pos _ _ _ _⟩

/-- E01: if the lower arity is at least the upper arity and its child is
lighter than an upper sibling, exchanging the two blocks strictly lowers the
actual whole-tree score. This works at any depth and for arbitrary other blocks. -/
theorem exchange_strict {p q : ℕ} (hpq : p ≤ q)
    (x y z : Tree) (top : Fin p → Tree) (bottom : Fin q → Tree) (c : Context)
    (hxy : y.mass < x.mass) :
    (c.fill (twoLevel p q y x z top bottom)).score <
      (c.fill (twoLevel p q x y z top bottom)).score := by
  let s := twoLevel p q y x z top bottom
  let t := twoLevel p q x y z top bottom
  have e := c.lift (t:=s) (u:=t) (exchange_mass _ _ _ _ _ _ _)
  have en := exchange_num_nonpos hpq x y z top bottom hxy.le
  have ed := exchange_den p q x y z top bottom
  change s.num ≤ t.num at en
  change s.den-t.den = x.mass-y.mass at ed
  have pn := c.pos (t:=t) (branch_num_pos _ _ _ _) (branch_den_pos _ _ _ _)
  have d : (c.fill t).den < (c.fill s).den := by linarith [e.2.2]
  change (c.fill s).num/(c.fill s).den < (c.fill t).num/(c.fill t).den
  have hnum : (c.fill s).num ≤ (c.fill t).num := by linarith [e.2.1]
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right hnum (pn.2.trans d).le)
  exact div_lt_div_of_pos_left pn.1 pn.2 d

theorem ordered_blocks_of_min {p q : ℕ} (hpq : p ≤ q) (x y z : Tree)
    (top : Fin p → Tree) (bottom : Fin q → Tree) (c : Context)
    (hm : ∀ t : Tree, t.leaves = (c.fill (twoLevel p q x y z top bottom)).leaves →
            (c.fill (twoLevel p q x y z top bottom)).score ≤ t.score) : x.mass ≤ y.mass := by
  by_contra hn
  have hi := exchange_strict hpq x y z top bottom c (lt_of_not_ge hn)
  exact (not_lt_of_ge (hm _ (c.leaves_eq (exchange_leaves _ _ _ _ _ _ _)))) hi

/-- In particular, a binary parent with two internal children cannot minimize:
orient the heavier child as x and swap with a proper part of the lighter child. -/
theorem heavier_sibling_excludes_min {q : ℕ} (x y z : Tree) (bottom : Fin q → Tree)
    (c : Context) (hm : (branch q y z bottom).mass ≤ x.mass) :
    let t := c.fill (twoLevel 0 q x y z Fin.elim0 bottom)
    ∃ u : Tree, u.leaves = t.leaves ∧ u.score < t.score := by
  have hpart : y.mass < (branch q y z bottom).mass := by
    change y.mass < y.mass + z.mass + _
    linarith [z.mass_pos, Finset.sum_nonneg (s:=Finset.univ) (fun i _ => (bottom i).mass_pos.le)]
  exact ⟨_,c.leaves_eq (exchange_leaves _ _ _ _ _ _ _),
    exchange_strict (Nat.zero_le q) x y z _ bottom c (hpart.trans_le hm)⟩

private theorem flip_in_context (p : ℕ) (a b : Tree) (f : Fin p → Tree) (c : Context) :
    (c.fill (branch p a b f)).leaves = (c.fill (branch p b a f)).leaves ∧
    (c.fill (branch p a b f)).score = (c.fill (branch p b a f)).score := by
  have hm : (branch p a b f).mass = (branch p b a f).mass := by simp only [mass]; ring
  have hn : (branch p a b f).num = (branch p b a f).num := by
    simp only [num, hm, div_eq_mul_inv]; ring
  have hd : (branch p a b f).den = (branch p b a f).den := by
    simp only [den, hm]; ring
  have e := c.lift hm
  have en : (c.fill (branch p a b f)).num = (c.fill (branch p b a f)).num := by linarith [e.2.1]
  have ed : (c.fill (branch p a b f)).den = (c.fill (branch p b a f)).den := by linarith [e.2.2]
  exact ⟨c.leaves_eq (by simp only [leaves, add_comm a.leaves b.leaves]), by simp only [score,en,ed]⟩

/-- A global minimizer cannot have two internal children both having at least its
own arity. For a binary parent this rules out *any* pair of internal children,
regardless of the degrees inside either subtree or elsewhere. -/
theorem two_internal_children_exclude_min {p q r : ℕ} (hpq : p ≤ q) (hpr : p ≤ r)
    (a b y z : Tree) (f : Fin p → Tree) (g : Fin q → Tree) (k : Fin r → Tree) (c : Context) :
    let t := c.fill (branch p (branch q a b g) (branch r y z k) f)
    ∃ u : Tree, u.leaves = t.leaves ∧ u.score < t.score := by
  let left := branch q a b g
  let right := branch r y z k
  have part (n : ℕ) (x v : Tree) (rest : Fin n → Tree) :
      x.mass < (branch n x v rest).mass := by
    change x.mass < x.mass + v.mass + _
    linarith [v.mass_pos, Finset.sum_nonneg (s:=Finset.univ) (fun i _ => (rest i).mass_pos.le)]
  rcases le_total right.mass left.mass with h | h
  · exact ⟨_, c.leaves_eq (exchange_leaves p r left y z f k),
      exchange_strict hpr left y z f k c ((part r y z k).trans_le h)⟩
  · have flip := flip_in_context p right left f c
    exact ⟨_, (c.leaves_eq (exchange_leaves p q right a b f g)).trans flip.1,
      (exchange_strict hpq right a b f g c ((part q a b g).trans_le h)).trans_eq flip.2⟩

end Tree
/-! Reduction of the two-level entropy deficit in E01 to one variable. Scale
the least block to 1. A variational proof then only needs shallow unit blocks
and one non-unit block in the deeper sibling group. -/
namespace Chord
open Set

def excess (l : List ℝ) := l.sum - (l.length : ℝ)
def G (a b : ℝ) := h (a+b) - h a - h b
def g (x : ℝ) := h x - h (x-1)

private theorem excess_nonneg (l : List ℝ) (hl : ∀ a ∈ l, 1 ≤ a) : 0 ≤ excess l := by
  induction l with
  | nil => simp [excess]
  | cons a l ih =>
    have ha := hl a (by simp)
    have ht := ih (fun b hb => hl b (by simp [hb]))
    simp only [excess,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at *
    linarith

/-- For fixed total and number of deep blocks, one large block and unit others
maximize the sum of x log x, and hence minimize the inner entropy. -/
theorem concentrated_entropy (l : List ℝ) (hl : ∀ a ∈ l, 1 ≤ a) :
    (l.map h).sum ≤ h (1 + excess l) := by
  induction l with
  | nil => simp [excess,h]
  | cons a l ih =>
    have ha := hl a (by simp)
    have hf : ∀ b ∈ l, 1 ≤ b := fun b hb => hl b (by simp [hb])
    have ht := ih hf
    have he := excess_nonneg l hf
    have hx := shift_mono (excess l) he (show (0:ℝ)<1 by norm_num) (by linarith : 0<a) ha
    change h (1 + excess l)-h 1 ≤ h (a + excess l)-h a at hx
    simp only [h, log_one, mul_zero] at hx
    have h1 : 1+excess (a::l)=a+excess l := by simp [excess]; ring
    rw [h1]
    simp only [List.map_cons,List.sum_cons]
    unfold h at *
    linarith

private theorem gain_mono_left {u v a : ℝ} (hu : 0 < u) (ha : 0 ≤ a) (hv : u ≤ v) :
    G u a ≤ G v a := by
  have h := shift_mono a ha hu (hu.trans_le hv) hv
  unfold G
  dsimp only at h
  linarith only [h]

private theorem gain_comm (u v : ℝ) : G u v = G v u := by unfold G; rw [add_comm]; ring

def outerEntropy (s : ℝ) (l : List ℝ) := h (s+l.sum) - h s - (l.map h).sum

private theorem outer_cons (s a : ℝ) (l : List ℝ) :
    outerEntropy s (a::l) = outerEntropy s l + G (s+l.sum) a := by
  simp only [outerEntropy,G,List.map_cons,List.sum_cons]
  rw [show s+(a+l.sum)=s+l.sum+a by ring]; ring

/-- Reducing every shallow block to 1 only decreases the outer entropy. -/
theorem shallow_entropy (s : ℝ) (hs : 0 < s) (l : List ℝ) (hl : ∀ a ∈ l, 1 ≤ a) :
    h (s+l.length) - h s ≤ outerEntropy s l := by
  induction l with
  | nil => simp [outerEntropy]
  | cons a l ih =>
    have ha := hl a (by simp)
    have hf : ∀ b ∈ l, 1 ≤ b := fun b hb => hl b (by simp [hb])
    have ht := ih hf
    have he := excess_nonneg l hf
    change 0 ≤ l.sum - l.length at he
    have hbase : 0 < s + l.length := by positivity
    have hu := gain_mono_left (a:=(1:ℝ)) hbase (by norm_num) (show s+l.length ≤ s+l.sum by linarith)
    have hv := gain_mono_left (a:=s+l.sum) (show (0:ℝ)<1 by norm_num) (by linarith) ha
    rw [gain_comm 1, gain_comm a] at hv
    rw [outer_cons]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [← add_assoc]
    have h0 : h 1 = 0 := by simp [h]
    unfold G at hu hv ⊢
    linarith

private theorem deriv_h {x : ℝ} (hx : 0 < x) : HasDerivAt h (log x+1) x :=
  Real.hasDerivAt_mul_log hx.ne'

private theorem deriv_g {x : ℝ} (hx : 1 < x) : HasDerivAt g (log x-log (x-1)) x := by
  have q := ((deriv_h (by linarith : 0<x-1)).comp x ((hasDerivAt_id x).sub_const 1))
  convert (deriv_h (by linarith : 0<x)).sub q using 1
  simp [g]

theorem entropy_per_unit_antitone : AntitoneOn (fun x => g x/(x-1)) (Ioi 1) := by
  have hd (x : ℝ) (hx : 1 < x) :
      HasDerivAt (fun u => g u/(u-1)) (-log x/(x-1)^2) x := by
    convert (deriv_g hx).div ((hasDerivAt_id x).sub_const 1) (by linarith : x-1≠0) using 1
    dsimp [g,h]
    ring
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 1)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
  intro x hx
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos_of_nonneg (log_pos (interior_subset hx)).le) (sq_nonneg _)

def delta (bp bq bN bNh b₂ s M Eout Ein : ℝ) :=
    (bp-bN-(s/(M-1))*(bNh-bN))*Eout +
    (bq-bN-(s/(M-1))*(bNh-bN))*Ein -
    (b₂-bNh)*s*(g M/(M-1))

/-- In the normalized two-level test the scalar deficit increases with total
mass and with both entropy terms in the admissible coefficient range. -/
theorem delta_mono {bp bq bN bNh b₂ s M M' X X' Y Y' : ℝ}
    (hb : bN ≤ bNh) (hp : bNh ≤ bp) (hq : bNh ≤ bq) (hb₂ : bNh ≤ b₂)
    (hs : 0 < s) (range : s+1 ≤ M) (hm : M ≤ M')
    (hx : 0 ≤ X) (hxx : X ≤ X') (hy : 0 ≤ Y) (hyy : Y ≤ Y') :
    delta bp bq bN bNh b₂ s M X Y ≤ delta bp bq bN bNh b₂ s M' X' Y' := by
  have hM : 1 < M := by linarith
  have hM' := hM.trans_le hm
  have hm1 : 0 < M-1 := by linarith
  have hfrac : s/(M'-1) ≤ s/(M-1) :=
    div_le_div_of_nonneg_left hs.le hm1 (by linarith)
  have hbound : s/(M-1) ≤ 1 := (div_le_one hm1).mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_right hfrac (sub_nonneg.mpr hb)
  have hmul' := mul_le_mul_of_nonneg_right hbound (sub_nonneg.mpr hb)
  rw [one_mul] at hmul'
  have p0 : 0 ≤ bp-bN-s/(M-1)*(bNh-bN) := by linarith
  have q0 : 0 ≤ bq-bN-s/(M-1)*(bNh-bN) := by linarith
  have px := mul_le_mul (show bp-bN-s/(M-1)*(bNh-bN) ≤ bp-bN-s/(M'-1)*(bNh-bN) by linarith)
    hxx hx (by linarith)
  have qy := mul_le_mul (show bq-bN-s/(M-1)*(bNh-bN) ≤ bq-bN-s/(M'-1)*(bNh-bN) by linarith)
    hyy hy (by linarith)
  have negterm := mul_le_mul_of_nonneg_left (entropy_per_unit_antitone hM hM' hm)
    (mul_nonneg (sub_nonneg.mpr hb₂) hs.le)
  exact sub_le_sub (add_le_add px qy) negterm

private theorem h_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : h a ≤ h b :=
  mul_le_mul hab (log_le_log (by linarith) hab) (log_nonneg ha) (by linarith)

def invLog (d : ℝ) := (log d)⁻¹

private theorem invLog_anti {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) : invLog b ≤ invLog a :=
  inv_anti₀ (log_pos ha) (log_le_log (by linarith) hab)

/-- E01-1, §2: at fixed group sizes and deep mass the normalized deficit of
arbitrary positive blocks is bounded below by the one-heavy-block expression.
The coefficients are the reciprocals of the actual log arities. -/
theorem reduce_to_one_heavy (outer inner : List ℝ)
    (ho : ∀ x ∈ outer, 1 ≤ x) (hi : ∀ x ∈ inner, 1 ≤ x)
    (hko : 2 ≤ outer.length) (hki : 2 ≤ inner.length) :
    let p : ℝ := outer.length+1
    let q : ℝ := inner.length
    let N : ℝ := outer.length+inner.length
    let s := inner.sum
    let F := delta (invLog p) (invLog q) (invLog N) (invLog (N-1)) (invLog 2) s
    F (s+outer.length) (h (s+outer.length)-h s) (h s-h (1+excess inner)) ≤
      F (s+outer.sum) (outerEntropy s outer) (h s-(inner.map h).sum) := by
  dsimp only
  have ho2 : (2:ℝ) ≤ outer.length := by exact_mod_cast hko
  have hi2 : (2:ℝ) ≤ inner.length := by exact_mod_cast hki
  have heo := excess_nonneg outer ho
  have hei := excess_nonneg inner hi
  change 0 ≤ outer.sum - outer.length at heo
  change 0 ≤ inner.sum - inner.length at hei
  have hp : 1 < (outer.length:ℝ)+1 := by linarith
  have hq : 1 < (inner.length:ℝ) := by linarith
  have hNm : 1 < (outer.length:ℝ)+inner.length-1 := by linarith
  have massPos : 0 < inner.sum := by linarith
  apply delta_mono (invLog_anti hNm (by linarith))
    (invLog_anti hp (by linarith)) (invLog_anti hq (by linarith))
    (invLog_anti (by norm_num) (by linarith)) massPos (by linarith) (by linarith)
  · exact sub_nonneg.mpr (h_mono (by linarith) (by linarith))
  · exact shallow_entropy _ massPos _ ho
  · apply sub_nonneg.mpr (h_mono _ _)
    · unfold excess; linarith
    · unfold excess; linarith
  · exact sub_le_sub_left (concentrated_entropy _ hi) _

def increment (s : ℝ) := log s - log (s-1)
def endpointG (k s : ℝ) := (s+k-1)*g s-s*g (s+k)

private theorem increment_lower {s : ℝ} (hs : 2 ≤ s) :
    2/(2*s-1) ≤ increment s := by
  have h := HeavyMono.log_lower (w:=s-1) (x:=1) (by linarith) (by norm_num)
  unfold HeavyMono.ell at h
  rw [sub_add_cancel] at h
  unfold increment
  apply (div_le_iff₀ (by linarith : 0 < 2*s-1)).mpr
  linarith only [show 2 ≤ (2*s-1)*(log s - log (s-1)) by nlinarith only [h]]

private theorem increment_upper {s : ℝ} (hs : 1 < s) :
    increment s ≤ 1/(s-1) := by
  have hs0 : 0<s := by linarith
  have hs1 : 0<s-1 := by linarith
  have h := log_le_sub_one_of_pos (div_pos hs0 hs1)
  rw [log_div hs0.ne' hs1.ne'] at h
  calc
    _ ≤ s/(s-1)-1 := h
    _ = _ := by field_simp

private theorem derivative_comparison {s k : ℝ} (hs : 2 ≤ s) (hk : 2 ≤ k) :
    s*increment (s+k) ≤ (s-1)*increment s := by
  have hsk : 1 < s+k := by linarith
  calc
    _ ≤ s*(1/(s+k-1)) := mul_le_mul_of_nonneg_left (increment_upper hsk) (by linarith)
    _ ≤ (s-1)*(2/(2*s-1)) := by
      rw [←mul_div_assoc, ←mul_div_assoc]
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      nlinarith only [mul_nonneg (show 0≤s-1 by linarith) (show 0≤k-2 by linarith), hs]
    _ ≤ _ := mul_le_mul_of_nonneg_left (increment_lower hs) (by linarith)

theorem endpointG_mono (k : ℝ) (hk : 2 ≤ k) : MonotoneOn (endpointG k) (Ici 2) := by
  let d := fun s => g s + (s+k-1)*increment s - g (s+k) - s*increment (s+k)
  have hd (s : ℝ) (hs : 2 ≤ s) : HasDerivAt (endpointG k) (d s) s := by
    have ds := deriv_g (by linarith : 1<s)
    have dk := (deriv_g (by linarith : 1<s+k)).comp s ((hasDerivAt_id s).add_const k)
    convert ((((hasDerivAt_id s).add_const k).sub_const 1).mul ds).sub
      ((hasDerivAt_id s).mul dk) using 1
    simp [d,increment]; ring
  have conc : ConcaveOn ℝ (Ioi 1) g := Broom.strictConcave_entropyDiff.concaveOn
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt)
  intro s hs
  have hs2 : 2 ≤ s := interior_subset hs
  have hss : 1 < s := by linarith
  have hsk := conc.slope_le_of_hasDerivAt hss (show 1<s+k by linarith)
    (show s<s+k by linarith) (deriv_g hss)
  rw [slope_def_field, add_sub_cancel_left] at hsk
  have hh := (div_le_iff₀ (by linarith : 0<k)).mp hsk
  change g (s+k)-g s ≤ increment s*k at hh
  dsimp only [d]
  nlinarith only [hh,derivative_comparison hs2 hk]

private theorem endpointG_three : 0 < endpointG 3 2 := by
  have hlog := log_lt_log (by norm_num : (0:ℝ)<5^5) (by norm_num : (5:ℝ)^5<2^12)
  rw [log_pow,log_pow] at hlog
  have h4 : log (4:ℝ) = 2*log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num
  norm_num [endpointG,g,h] at *
  linarith

theorem endpointG_pos {s k : ℝ} (hs : 2 ≤ s) (hk : 3 ≤ k) : 0 < endpointG k s := by
  have h3 := endpointG_three.trans_le (endpointG_mono 3 (by norm_num) (left_mem_Ici : (2:ℝ)∈Ici 2) hs hs)
  have hgf := entropy_per_unit_antitone (show 1<s+3 by linarith) (show 1<s+k by linarith) (by linarith)
  have hp3 : 0 < s+3-1 := by linarith
  have hpk : 0 < s+k-1 := by linarith
  have hf := (div_le_div_iff₀ hpk hp3).mp hgf
  have first := mul_pos h3 hpk
  have second := mul_le_mul_of_nonneg_left hf (show 0 ≤ s by linarith)
  apply pos_of_mul_pos_left (b:=s+3-1) _ hp3.le
  unfold endpointG at *
  nlinarith only [first,second]

/-- Strict positivity of the full q=2 endpoint in equation (4) of E01-1, for
all k ≥ 3 and all real s ≥ 2. -/
theorem endpoint_positive_large {s k : ℝ} (hs : 2 ≤ s) (hk : 3 ≤ k) :
    0 < (k-1)*(invLog (k+1)-invLog (k+2))*(h (s+k)-h (s-1)) +
      (invLog 2-invLog (k+1))*endpointG k s := by
  have ha : invLog (k+2) < invLog (k+1) := by
    apply inv_strictAnti₀ (log_pos (by linarith))
    exact log_lt_log (by linarith) (by linarith)
  have hc := h_mono (show 1 ≤ s-1 by linarith) (show s-1 ≤ s+k by linarith)
  have hb' : invLog (k+1) < invLog 2 := by
    apply inv_strictAnti₀ (log_pos (by norm_num))
    exact log_lt_log (by norm_num) (by linarith)
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr ha.le)) (sub_nonneg.mpr hc))
    (mul_pos (sub_pos.mpr hb') (endpointG_pos hs hk))

private theorem endpoint_four_at_two :
    0 < (invLog 3-invLog 4)*(h 4-h 1)+(invLog 2-invLog 3)*endpointG 2 2 := by
  have l2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have l3 : 0 < log (3:ℝ) := log_pos (by norm_num)
  have h4 : log (4:ℝ) = 2*log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num
  have id : (invLog 3-invLog 4)*(h 4-h 1)+(invLog 2-invLog 3)*endpointG 2 2 =
      (6*(log 3)^2-20*log 3*log 2+18*(log 2)^2)/(log 2*log 3) := by
    norm_num [invLog,endpointG,g,h,h4]
    field_simp
    ring
  rw [id]
  apply div_pos _ (mul_pos l2 l3)
  nlinarith only [sq_nonneg (3*log 3-5*log 2), sq_pos_of_pos l2]

theorem endpoint_positive_four {s : ℝ} (hs : 2 ≤ s) :
    0 < (invLog 3-invLog 4)*(h (s+2)-h (s-1))+(invLog 2-invLog 3)*endpointG 2 s := by
  have he := shift_mono 3 (by norm_num) (by norm_num : (0:ℝ)<1)
    (by linarith : 0<s-1) (by linarith : 1 ≤ s-1)
  change h (1+3)-h 1 ≤ h (s-1+3)-h (s-1) at he
  rw [show (1:ℝ)+3=4 by norm_num, show s-1+3=s+2 by ring] at he
  have hg := endpointG_mono 2 (by norm_num) (left_mem_Ici : (2:ℝ)∈Ici 2) hs hs
  exact endpoint_four_at_two.trans_le (add_le_add
    (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr (invLog_anti (by norm_num) (by norm_num))))
    (mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr (invLog_anti (by norm_num) (by norm_num)))))

/-- Correspondence between the deficit and its positive endpoint decomposition.
k counts the shallow blocks, and s is the total mass of the two deep blocks. -/
theorem pair_endpoint {s : ℝ} (hs : 2 ≤ s) (k : ℕ) (hk : 2 ≤ k) :
    0 < delta (invLog (k+1 : ℝ)) (invLog 2) (invLog (k+2 : ℝ))
      (invLog (k+1 : ℝ)) (invLog 2) s (s+k) (h (s+k)-h s) (h s-h (s-1)) := by
  have hk2 : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have hm : 0 < s+k-1 := by linarith
  have eqn : (s+k-1) * delta (invLog (k+1 : ℝ)) (invLog 2) (invLog (k+2 : ℝ))
      (invLog (k+1 : ℝ)) (invLog 2) s (s+k) (h (s+k)-h s) (h s-h (s-1)) =
      (k-1 : ℝ)*(invLog (k+1 : ℝ)-invLog (k+2 : ℝ))*(h (s+k)-h (s-1))+
      (invLog 2-invLog (k+1 : ℝ))*endpointG k s := by
    unfold delta endpointG
    rw [show g s = h s-h (s-1) from rfl]
    field_simp [hm.ne']; ring
  apply pos_of_mul_pos_right (a:=s+k-1) _ hm.le
  rw [eqn]
  rcases hk.eq_or_lt with he | he
  · subst k; norm_num only [Nat.cast_ofNat, show (2:ℝ)-1=1 by norm_num, one_mul,
      show (2:ℝ)+1=3 by norm_num, show (2:ℝ)+2=4 by norm_num]
    exact endpoint_positive_four hs
  · exact endpoint_positive_large hs (by exact_mod_cast (show 3 ≤ k by omega))

private def rootTerm (M p : ℝ) := (h M-h (M-p+1))/log p
private def innerTerm (w q : ℝ) := (h (q+(w-1))-h w)/log q
private def reduced (w N q : ℝ) :=
  let M := w+N-1
  let p := N-q+1
  let s := q+(w-1)
  let E := h M-h w
  rootTerm M p + innerTerm w q - (invLog N*E +
    s/(M-1)*((invLog (N-1)-invLog N)*E+(invLog 2-invLog (N-1))*g M))

private theorem reduced_eq_delta (w N q : ℝ) :
    let M := w+N-1
    let p := N-q+1
    let s := q+(w-1)
    reduced w N q = delta (invLog p) (invLog q) (invLog N) (invLog (N-1))
      (invLog 2) s M (h M-h s) (h s-h w) := by
  dsimp only
  unfold reduced rootTerm innerTerm delta invLog
  simp only [div_eq_mul_inv,show w+N-1-(N-q+1)+1=q+(w-1) by ring]
  ring

private theorem reduced_pair (w : ℝ) (hw : 1 ≤ w) (k : ℕ) (hk : 2 ≤ k) :
    0 < reduced w (k+2 : ℝ) 2 := by
  rw [reduced_eq_delta]
  convert pair_endpoint (s:=w+1) (by linarith) k hk using 1
  all_goals ring_nf

private theorem reduced_last (w N : ℝ) (hp : 1 < w+N-1) : reduced w N (N-1) = 0 := by
  rw [reduced_eq_delta]
  unfold delta
  rw [show N-(N-1)+1=2 by ring, show N-1+(w-1)=w+N-1-1 by ring,
    div_self (by linarith : w+N-1-1≠0)]
  unfold g
  field_simp [show w+N-1-1 ≠ 0 by linarith]
  ring

private theorem reduced_midpoint (w N x : ℝ) (hw : 1 ≤ w) (hx : 2 ≤ x) (hn : x+2 ≤ N-1) :
    reduced w N x + reduced w N (x+2) < 2 * reduced w N (x+1) := by
  let M := w+N-1
  have hroot := Broom.rootTerm_midpoint (m:=M) (d:=N-x)
    (by linarith) (by dsimp only [M]; linarith)
  change rootTerm M (N-x-1) + rootTerm M (N-x+1) < 2*rootTerm M (N-x) at hroot
  have hinner := HeavyJumpCurve.normalized_second_nonpos hw (show 1<x by linarith)
  change (innerTerm w (x+1+1)-innerTerm w (x+1)) -
    (innerTerm w (x+1)-innerTerm w x) ≤ 0 at hinner
  rw [show x+1+1=x+2 by ring] at hinner
  unfold reduced
  change rootTerm M _ + _ - _ + (rootTerm M _ + _ - _) < 2 * (rootTerm M _ + _ - _)
  rw [show N-(x+2)+1=N-x-1 by ring, show N-(x+1)+1=N-x by ring]
  linear_combination hroot + hinner

/-- Discrete concavity propagates a positive left endpoint and a nonnegative
right endpoint to strict positivity before the right endpoint. -/
private theorem axis_positive (f : ℕ → ℝ) (K : ℕ) (hl : 0 < f 0) (hr : 0 ≤ f K)
    (hmid : ∀ i, i+2 ≤ K → f i+f (i+2) < 2*f (i+1)) :
    ∀ j, j < K → 0 < f j := by
  have no_drop (j : ℕ) (hj : j+1 < K) (h1 : f (j+1) ≤ 0) (h0 : 0 < f j) : False := by
    have fall : ∀ t, j+1+t ≤ K → f (j+1+t) ≤ 0 ∧ f (j+1+t) < f (j+t) := by
      intro t
      induction t with
      | zero => intro _; simp only [Nat.add_zero]; exact ⟨h1, lt_of_le_of_lt h1 h0⟩
      | succ t ih =>
        intro ht
        have prev := ih (by omega)
        have step := hmid (j+t) (by omega)
        rw [show j+t+2=j+1+(t+1) by omega, show j+t+1=j+1+t by omega] at step
        rw [show j+(t+1)=j+1+t by omega]
        exact ⟨by linarith [prev.1,prev.2], by linarith [prev.2]⟩
    have ht := fall (K-(j+1)) (by omega)
    have hp := fall (K-(j+2)) (by omega)
    rw [show j+1+(K-(j+1))=K by omega,
      show j+(K-(j+1))=j+1+(K-(j+2)) by omega] at ht
    exact (hr.trans_lt (ht.2.trans_le hp.1)).false
  intro j
  induction j with
  | zero => intro _; exact hl
  | succ j ih =>
    intro hj
    by_contra hn
    exact no_drop j hj (le_of_not_gt hn) (ih (by omega))

/-- Positivity of the reduced point for all integer lower arities from 2
through N-2, with no bound on the one real heavy weight. -/
theorem reduced_positive (w : ℝ) (hw : 1 ≤ w) (a b : ℕ) :
    0 < reduced w (a+b+4 : ℝ) (b+2 : ℝ) := by
  let N : ℝ := a+b+4
  let K := a+b+1
  let f := fun i : ℕ => reduced w N (i+2 : ℝ)
  have hl : 0 < f 0 := by
    have h := reduced_pair w hw (a+b+2) (by omega)
    change 0 < reduced w N ((0:ℕ)+2 : ℝ)
    dsimp [N]; push_cast at h ⊢
    convert h using 1
    all_goals ring_nf
  have hr : 0 ≤ f K := by
    have h := reduced_last w N (by dsimp only [N]; linarith [Nat.cast_nonneg (α:=ℝ) a, Nat.cast_nonneg (α:=ℝ) b])
    have e : (K:ℝ)+2 = N-1 := by dsimp [K,N]; push_cast; ring
    change 0 ≤ reduced w N ((K:ℝ)+2)
    rw [e,h]
  have hmid (i : ℕ) (hi : i+2 ≤ K) : f i+f (i+2) < 2*f (i+1) := by
    have hi' : (i:ℝ)+2 ≤ (K:ℝ) := by exact_mod_cast hi
    have eq : (K:ℝ)+2 = N-1 := by dsimp [K,N]; push_cast; ring
    have h := reduced_midpoint w N (i+2) hw (by linarith [Nat.cast_nonneg (α:=ℝ) i]) (by linarith)
    dsimp only [f]
    push_cast
    convert h using 1
    all_goals ring_nf
  exact axis_positive f K hl hr hmid b (by dsimp only [K]; omega)

/-- Local entropy chord for *all* normalized block masses. The chosen lightest
block has unit mass. Outer lists contain p-1 shallow blocks, inner lists the q
deep blocks; both lists have at least two members. -/
theorem strict_chord (outer inner : List ℝ)
    (ho : ∀ x ∈ outer, 1 ≤ x) (hi : ∀ x ∈ inner, 1 ≤ x)
    (hko : 2 ≤ outer.length) (hki : 2 ≤ inner.length) :
    let p : ℝ := outer.length+1
    let q : ℝ := inner.length
    let N : ℝ := outer.length+inner.length
    let s := inner.sum
    let M := s+outer.sum
    0 < delta (invLog p) (invLog q) (invLog N) (invLog (N-1)) (invLog 2) s M
      (outerEntropy s outer) (h s-(inner.map h).sum) := by
  have hb := reduce_to_one_heavy outer inner ho hi hko hki
  dsimp only at hb ⊢
  apply lt_of_lt_of_le _ hb
  let a := outer.length-2
  let b := inner.length-2
  have hoa : outer.length = a+2 := by dsimp [a]; omega
  have hib : inner.length = b+2 := by dsimp [b]; omega
  have he := excess_nonneg inner hi
  let w := 1+excess inner
  have hw : 1 ≤ w := by dsimp [w]; linarith
  have hh := reduced_positive w hw a b
  rw [reduced_eq_delta] at hh
  have ssum : inner.sum = w+b+1 := by
    dsimp only [w,excess]; rw [hib]; push_cast; ring
  rw [hoa,hib]
  change 0 < delta _ _ _ _ _ inner.sum _ _ (h inner.sum - h w)
  rw [ssum]
  push_cast
  convert hh using 1
  all_goals ring_nf

/-- If the intermediate configuration lies strictly above the chord and has
the interpolated denominator, either flattening it or promoting a lightest block
strictly improves the linear objective for any whole-tree parameter. -/
theorem chord_improvement {t AU AF AD BU BF BD : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hA : (1-t)*AF+t*AD < AU) (hB : BU=(1-t)*BF+t*BD) (r : ℝ) :
    AF-r*BF < AU-r*BU ∨ AD-r*BD < AU-r*BU := by
  by_contra! h
  have l := mul_le_mul_of_nonneg_left h.1 (sub_nonneg.mpr ht')
  have d := mul_le_mul_of_nonneg_left h.2 ht
  rw [hB] at l d
  nlinarith only [l,d,hA]

def entropy (l : List ℝ) := h l.sum - (l.map h).sum

private theorem h_scale {m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    h (m*x) = m*h x + (m*log m)*x := by
  unfold h; rw [log_mul hm.ne' hx.ne']; ring

private theorem sum_scale (m : ℝ) (l : List ℝ) :
    (l.map (fun x => m*x)).sum = m*l.sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih,mul_add]

private theorem sum_h_scale {m : ℝ} (hm : 0 < m) (l : List ℝ) (hl : ∀ x ∈ l, 0 < x) :
    ((l.map (fun x => m*x)).map h).sum =
      m*(l.map h).sum + (m*log m)*l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons, h_scale hm (hl a (by simp)), ih (fun x hx => hl x (by simp [hx]))]
    ring

private theorem entropy_scale {m : ℝ} (hm : 0 < m) (l : List ℝ) (hl : ∀ x ∈ l, 0 < x)
    (hs : 0 < l.sum) :
    entropy (l.map fun x => m*x) = m*entropy l := by
  simp only [entropy,sum_scale,sum_h_scale hm l hl,h_scale hm hs]; ring

/-- Numerator and denominator contributions from the two original adjacent nodes,
the completely flat branch, and a binary root with the lightest block isolated.
The numerators depend only on child masses, allowing the blocks to be entire trees. -/
def oldA (o i : List ℝ) :=
  invLog (o.length+1 : ℝ)*entropy (i.sum::o) + invLog (i.length:ℝ)*entropy i
def flatA (o i : List ℝ) := invLog (o.length+i.length : ℝ)*entropy (o++i)
def splitA (light : ℝ) (rest : List ℝ) :=
  invLog 2 * entropy [light,rest.sum] + invLog (rest.length : ℝ)*entropy rest

/-- Strict convex-combination inequality for the actual three local numerators
in the units where the lightest block is 1. The permutation records which block
is removed; it may belong to either group. -/
private theorem normalized_local_chord (o i rest : List ℝ) (perm : (o++i).Perm (1::rest))
    (ho : ∀ x ∈ o, 1 ≤ x) (hi : ∀ x ∈ i, 1 ≤ x) (hko : 2 ≤ o.length) (hki : 2 ≤ i.length) :
    let M := i.sum+o.sum
    let t := i.sum/(M-1)
    (1-t)*flatA o i + t*splitA 1 rest < oldA o i := by
  have dl := strict_chord o i ho hi hko hki
  dsimp only at dl ⊢
  have len := perm.length_eq
  simp only [List.length_append,List.length_cons] at len
  have nrest : (rest.length:ℝ) = o.length+i.length-1 := by
    have hh : (rest.length:ℝ)+1=o.length+i.length := by exact_mod_cast len.symm
    linarith
  have ms := perm.sum_eq
  simp only [List.sum_cons,List.sum_append] at ms
  have mrest : rest.sum = i.sum+o.sum-1 := by linarith
  have mhs := (perm.map h).sum_eq
  simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,show h 1 = 0 by simp [h],zero_add] at mhs
  have ei := excess_nonneg i hi
  have eo := excess_nonneg o ho
  have k1 : (2:ℝ) ≤ i.length := by exact_mod_cast hki
  have k2 : (2:ℝ) ≤ o.length := by exact_mod_cast hko
  change 0 ≤ i.sum-i.length at ei
  change 0 ≤ o.sum-o.length at eo
  have hp : i.sum+o.sum-1 ≠ 0 := by linarith
  have hrem : 1+rest.sum=i.sum+o.sum := by linarith
  unfold delta outerEntropy at dl
  simp only [oldA,flatA,splitA,entropy,List.sum_cons,List.map_cons,List.sum_append,
    List.map_append,List.sum_nil,List.map_nil,add_zero,hrem,nrest,←mhs,
    show h 1=0 by simp [h],zero_add,mrest,show o.sum+i.sum=i.sum+o.sum by ring]
  unfold g at dl
  rw [show 1+(i.sum+o.sum-1)=i.sum+o.sum by ring]
  linear_combination dl

/-- One of the two candidate rewiring operations strictly decreases A-rB.
All local masses are in units of the lightest block. -/
theorem local_choice_normalized (o i rest : List ℝ) (perm : (o++i).Perm (1::rest))
    (ho : ∀ x ∈ o, 1 ≤ x) (hi : ∀ x ∈ i, 1 ≤ x) (hko : 2 ≤ o.length) (hki : 2 ≤ i.length)
    (r : ℝ) :
    let M := i.sum+o.sum
    flatA o i-r*M < oldA o i-r*(M+i.sum) ∨
      splitA 1 rest-r*(2*M-1) < oldA o i-r*(M+i.sum) := by
  let M := i.sum+o.sum
  let t := i.sum/(M-1)
  have ei := excess_nonneg i hi
  have eo := excess_nonneg o ho
  change 0 ≤ i.sum-i.length at ei
  change 0 ≤ o.sum-o.length at eo
  have k1 : (2:ℝ) ≤ i.length := by exact_mod_cast hki
  have k2 : (2:ℝ) ≤ o.length := by exact_mod_cast hko
  have hm : 0 < M-1 := by dsimp [M]; linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hm.le
  have ht1 : t ≤ 1 := (div_le_one hm).mpr (by dsimp [M]; linarith)
  apply chord_improvement ht0 ht1 (normalized_local_chord o i rest perm ho hi hko hki) _ r
  dsimp only [t,M]
  field_simp [hm.ne']; ring

private theorem sum_pos_of_lower (l : List ℝ) (hl : ∀ x ∈ l, 1 ≤ x) (hk : 1 ≤ l.length) :
    0 < l.sum := by
  have h := excess_nonneg l hl
  have h1 : (1:ℝ) ≤ l.length := by exact_mod_cast hk
  unfold excess at h; linarith

private theorem scale_oldA {m : ℝ} (hm : 0 < m) (o i : List ℝ)
    (ho : ∀ x ∈ o, 0 < x) (hi : ∀ x ∈ i, 0 < x) (hsi : 0 < i.sum) (hso : 0 < o.sum) :
    oldA (o.map (m*·)) (i.map (m*·)) = m*oldA o i := by
  have hlin : ∀ x ∈ i.sum::o, 0 < x := by simpa using And.intro hsi ho
  have hsum : 0 < (i.sum::o).sum := add_pos hsi hso
  have h := entropy_scale hm (i.sum::o) hlin hsum
  unfold oldA
  simp only [List.length_map,sum_scale]
  rw [List.map_cons] at h
  rw [h, entropy_scale hm i hi hsi]
  ring

private theorem scale_flatA {m : ℝ} (hm : 0 < m) (o i : List ℝ)
    (ho : ∀ x ∈ o, 0 < x) (hi : ∀ x ∈ i, 0 < x) (hsi : 0 < i.sum) (hso : 0 < o.sum) :
    flatA (o.map (m*·)) (i.map (m*·)) = m*flatA o i := by
  unfold flatA
  have hpos : ∀ x ∈ o++i, 0 < x := fun x hx => (List.mem_append.mp hx).elim (ho x) (hi x)
  simp only [List.length_map, ←List.map_append, entropy_scale hm _ hpos
    (by simpa using add_pos hso hsi : 0 < (o++i).sum)]
  ring

private theorem scale_splitA {m : ℝ} (hm : 0 < m) (rest : List ℝ)
    (hr : ∀ x ∈ rest, 0 < x) (hrs : 0 < rest.sum) :
    splitA m (rest.map (m*·)) = m*splitA 1 rest := by
  have hp : ∀ x ∈ [(1:ℝ),rest.sum], 0 < x := by simp [hrs]
  have hs : 0 < [(1:ℝ),rest.sum].sum := by simp; linarith
  have h := entropy_scale hm [1,rest.sum] hp hs
  simp only [List.map_cons,List.map_nil,mul_one] at h
  simp only [splitA, List.length_map, sum_scale, h, entropy_scale hm rest hr hrs]
  ring

/-- Removing the normalization: p≥3, q≥2, arbitrary positive block weights.
Here m is a lightest block picked from either of the two groups. -/
theorem rewiring_choice (o i rest : List ℝ) (m r : ℝ) (hm : 0 < m)
    (perm : (o++i).Perm (m::rest))
    (ho : ∀ x ∈ o, m ≤ x) (hi : ∀ x ∈ i, m ≤ x)
    (hko : 2 ≤ o.length) (hki : 2 ≤ i.length) :
    let M := i.sum+o.sum
    flatA o i-r*M < oldA o i-r*(M+i.sum) ∨
      splitA m rest-r*(2*M-m) < oldA o i-r*(M+i.sum) := by
  let scaleDown := fun x : ℝ => x/m
  let O := o.map scaleDown
  let I := i.map scaleDown
  let R := rest.map scaleDown
  have one : scaleDown m=1 := div_self hm.ne'
  have recover (l : List ℝ) : (l.map scaleDown).map (m*·) = l := by
    have e (x : ℝ) : m*(x/m)=x := by field_simp
    simp [scaleDown,List.map_map,Function.comp_def,e]
  have perm' := perm.map scaleDown
  simp only [List.map_append,List.map_cons,one] at perm'
  have lower (l : List ℝ) (h : ∀ x ∈ l, m≤x) : ∀ x ∈ l.map scaleDown, 1 ≤ x := by
    intro x hx; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact (one_le_div hm).mpr (h z hz)
  have ol : 2 ≤ O.length := by simpa [O] using hko
  have il : 2 ≤ I.length := by simpa [I] using hki
  have oo := lower o ho
  have ii := lower i hi
  have op : ∀ x ∈ O, 0 < x := fun x hx => zero_lt_one.trans_le (oo x hx)
  have ip : ∀ x ∈ I, 0 < x := fun x hx => zero_lt_one.trans_le (ii x hx)
  have so := sum_pos_of_lower O oo (by omega)
  have si := sum_pos_of_lower I ii (by omega)
  have rp : ∀ x ∈ R, 0 < x := by
    intro x hx
    have hmem : x ∈ O++I := perm'.mem_iff.mpr (List.mem_cons_of_mem _ hx)
    exact (List.mem_append.mp hmem).elim (op x) (ip x)
  have rs : 0 < R.sum := by
    have he := perm'.sum_eq
    change (O++I).sum = (1::R).sum at he
    simp only [List.sum_append, List.sum_cons] at he
    have a := excess_nonneg O oo
    have b := excess_nonneg I ii
    have nO : (2:ℝ) ≤ O.length := by exact_mod_cast ol
    have nI : (2:ℝ) ≤ I.length := by exact_mod_cast il
    unfold excess at a b; linarith
  have hoA := scale_oldA hm O I op ip si so
  have hfA := scale_flatA hm O I op ip si so
  have hsA := scale_splitA hm R rp rs
  have osm := sum_scale m O
  have ism := sum_scale m I
  have Oeq : O.map (m*·) = o := recover o
  have Ieq : I.map (m*·) = i := recover i
  have Req : R.map (m*·) = rest := recover rest
  rw [Oeq,Ieq] at hoA hfA
  rw [Req] at hsA
  rw [Oeq] at osm
  rw [Ieq] at ism
  rcases local_choice_normalized O I R perm' oo ii ol il r with h | h
  · left; dsimp only
    rw [hoA,hfA,osm,ism]
    nlinarith only [mul_lt_mul_of_pos_left h hm]
  · right; dsimp only
    rw [hoA,hsA,osm,ism]
    nlinarith only [mul_lt_mul_of_pos_left h hm]


end Chord

end ExtensionExtrema.Exchange
