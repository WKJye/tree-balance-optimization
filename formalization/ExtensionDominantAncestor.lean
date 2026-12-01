import ExtensionHeavyLimit
import ExtensionCloneEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! E02. An arbitrary marked clone whose own mass W increases. Every
strict ancestor retains its own weight and all off-path child subtrees. -/
noncomputable section
namespace Research.DominantAncestor
open ExtensionExtrema CloneTree Real Filter Finset
open scoped Topology

inductive Path where
  | marked (n : ℕ) (children : Fin n → CloneTree)
  | above (w : ℝ) (n : ℕ) (sides : Fin n → CloneTree) (down : Path)

def Path.tree (W : ℝ) : Path → CloneTree
  | .marked n c => .node W n c
  | .above w n c down => .node w (n+1) (Fin.cons (down.tree W) c)

def Path.depth : Path → ℕ
  | .marked _ _ => 0
  | .above _ _ _ down => down.depth + 1

def Path.leading : Path → ℝ
  | .marked _ _ => 0
  | .above _ n c down => (∑ i, (c i).mass)/log (n+1:ℕ)+down.leading

def Path.Admissible : Path → Prop
  | .marked _ c => ∀ i, 0 ≤ (c i).mass
  | .above w n c down => 0≤w ∧ 1≤n ∧ (∀ i, 0≤(c i).mass) ∧ down.Admissible

private theorem mass_formula (p : Path) (W : ℝ) : (p.tree W).mass=W+(p.tree 0).mass := by
  induction p with
  | marked n c => simp [Path.tree,mass]
  | above w n c down ih =>
    simp [Path.tree,mass,Fin.sum_univ_succ,ih]
    ring

private theorem off_nonneg (p : Path) (H : p.Admissible) : 0 ≤ (p.tree 0).mass := by
  induction p with
  | marked n c => exact add_nonneg le_rfl (sum_nonneg (fun i _ => H i))
  | above w n c down ih =>
    simp only [Path.tree,mass,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    exact add_nonneg H.1 (add_nonneg (ih H.2.2.2) (sum_nonneg (fun i _ => H.2.2.1 i)))

theorem den_formula (p : Path) (W : ℝ) : (p.tree W).den=p.depth*W+(p.tree 0).den := by
  induction p with
  | marked n c => simp [Path.tree,Path.depth,den]
  | above w n c down ih =>
    simp only [Path.tree,Path.depth,den,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
      Nat.cast_succ,ih,mass_formula down W]; ring

private theorem err_zero {s : ℝ} (hs : 0≤s) :
    Tendsto (fun W : ℝ => HeavyLimit.err W s) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun W : ℝ => s^2/W) atTop (𝓝 0))
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with W hw using (HeavyLimit.err_bounds hw hs).1
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with W hw
    apply (le_div_iff₀ hw).2
    simpa [mul_comm] using (HeavyLimit.err_bounds hw hs).2

/-- The entropy jump on a strict ancestor contributes its whole side
mass against log W. The constant shift is its heavy-child background. -/
private theorem increment_limit (t s : ℝ) (ht : 0≤t) (hs : 0≤s) :
    Tendsto (fun W : ℝ => (h ((W+t)+s)-h (W+t))/log W) atTop (𝓝 s) := by
  have e := ((err_zero (add_nonneg ht hs)).sub (err_zero ht)).add (tendsto_const_nhds (x:=s))
  have hrem := e.div_atTop tendsto_log_atTop
  have v := (tendsto_const_nhds (x:=s)).add hrem
  simp only [add_zero] at v
  apply v.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with W hW
  have hl := (log_pos hW).ne'
  change s+(HeavyLimit.err W (t+s)-HeavyLimit.err W t+s)/log W=_
  unfold HeavyLimit.err
  change s+(h (W+(t+s))-h W-(t+s)*(log W+1)-(h (W+t)-h W-t*(log W+1))+s)/log W=_
  rw [←add_assoc W t s]
  field_simp; ring

theorem numerator_limit (p : Path) (H : p.Admissible) :
    Tendsto (fun W : ℝ => (p.tree W).num/log W) atTop (𝓝 p.leading) := by
  induction p with
  | marked n c =>
    exact tendsto_const_nhds.div_atTop tendsto_log_atTop
  | above w n c down ih =>
    let t := (down.tree 0).mass
    let s := ∑ i, (c i).mass
    let v := ∑ i, h (c i).mass
    let z := ∑ i, (c i).num
    have hinc := increment_limit t s (off_nonneg down H.2.2.2) (sum_nonneg (fun i _ => H.2.2.1 i))
    have vu := (tendsto_const_nhds (x:=v)).div_atTop tendsto_log_atTop
    have zu := (tendsto_const_nhds (x:=z)).div_atTop tendsto_log_atTop
    have a := (((hinc.sub vu).div_const (log (n+1:ℕ))).add (ih H.2.2.2)).add zu
    simp only [sub_zero,add_zero] at a
    apply a.congr
    intro W
    simp only [Path.tree,num,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,mass_formula down W]
    dsimp [t,s,v,z]
    ring

/-- Manuscript's fixed-tree leading coefficient for a nonroot heavy clone. -/
theorem score_limit (p : Path) (H : p.Admissible) (hd : 0 < p.depth) :
    Tendsto (fun W : ℝ => (W/log W)*(p.tree W).score) atTop (𝓝 (p.leading/p.depth)) := by
  have hdz : (p.depth:ℝ)≠0 := by exact_mod_cast hd.ne'
  have d := (tendsto_const_nhds (x:=(p.depth:ℝ))).add
    ((tendsto_const_nhds (x:=(p.tree 0).den)).div_atTop tendsto_id)
  simp only [add_zero] at d
  apply ((numerator_limit p H).div d hdz).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with W hW
  unfold CloneTree.score
  rw [den_formula p W]
  change _ / ((p.depth:ℝ)+(p.tree 0).den/W)=_
  rw [show (p.depth:ℝ)+(p.tree 0).den/W=(p.depth*W+(p.tree 0).den)/W by field_simp, div_div_eq_mul_div]
  ring

/-- Positive internal self-masses; all leaf masses are at least a. -/
def Background (a : ℝ) : CloneTree → Prop
  | .node w n c => 0<w ∧ (n=0 → a≤w) ∧ ∀ i, Background a (c i)

def LightLeaf (a : ℝ) : CloneTree → Prop
  | .node w n _ => n=0 ∧ w=a

private theorem background_mass {a : ℝ} (ha : 0<a) (t : CloneTree) (ht : Background a t) :
    a≤t.mass ∧ (t.mass=a ↔ LightLeaf a t) := by
  induction t with
  | node w n c ih =>
    by_cases hn : n=0
    · subst n; simpa [mass,LightLeaf] using ht.2.1 rfl
    · let i : Fin n := ⟨0,Nat.pos_of_ne_zero hn⟩
      have lb (j) := (ih j (ht.2.2 j)).1
      have hs := (lb i).trans (single_le_sum (fun j _ => ha.le.trans (lb j)) (mem_univ i))
      have hgt : a < w+∑ j, (c j).mass := by linarith [ht.1]
      simpa [mass,LightLeaf,hn,ne_of_gt hgt] using hgt.le

def Path.Bounded (a : ℝ) : Path → Prop
  | .marked _ _ => True
  | .above _ _ c p => (∀ i, Background a (c i)) ∧ p.Bounded a

def Path.LightPath (a : ℝ) : Path → Prop
  | .marked _ _ => True
  | .above _ n c p => n=1 ∧ (∀ i, LightLeaf a (c i)) ∧ p.LightPath a

private theorem strict_power {n : ℕ} (hn : 2≤n) : n+1<2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [Nat.two_pow_succ]; omega

private theorem local_leading {a : ℝ} (ha : 0<a) {n : ℕ} (hn : 1≤n)
    (c : Fin n → CloneTree) (hc : ∀ i, Background a (c i)) :
    a/log 2 ≤ (∑ i, (c i).mass)/log (n+1:ℕ) ∧
      ((∑ i, (c i).mass)/log (n+1:ℕ) = a/log 2 ↔ n=1 ∧ ∀ i, LightLeaf a (c i)) := by
  have h2 : 0<log (2:ℝ) := log_pos (by norm_num)
  have lb (i) := (background_mass ha (c i) (hc i)).1
  by_cases h1 : n=1
  · subst n
    simp only [Fin.sum_univ_one, Nat.reduceAdd,Nat.cast_ofNat,div_le_div_iff_of_pos_right h2,
      div_left_inj' h2.ne',true_and,Fin.forall_fin_one]
    exact ⟨lb 0,(background_mass ha (c 0) (hc 0)).2⟩
  · have hPow := strict_power (n:=n) (by omega)
    have hLog := log_lt_log (by positivity : (0:ℝ)<(n+1:ℕ))
      (show ((n+1:ℕ):ℝ)<(2:ℝ)^n by exact_mod_cast hPow)
    rw [log_pow] at hLog
    have hpos : 0<log (n+1:ℕ) := log_pos (by exact_mod_cast (show 1<n+1 by omega))
    have hs : (n:ℝ)*a ≤ ∑ i, (c i).mass := by
      simpa using sum_le_sum (fun i (_:i∈Finset.univ) => lb i)
    have strict : a/log 2 < (∑ i, (c i).mass)/log (n+1:ℕ) := by
      rw [div_lt_div_iff₀ h2 hpos]
      nlinarith only [mul_lt_mul_of_pos_left hLog ha,mul_le_mul_of_nonneg_right hs h2.le]
    exact ⟨strict.le, ⟨fun eq => (strict.ne' eq).elim, fun H => (h1 H.1).elim⟩⟩

private theorem path_leading {a : ℝ} (ha : 0<a) (p : Path) (ok : p.Admissible)
    (hb : p.Bounded a) :
    p.depth*(a/log 2) ≤ p.leading ∧
      (p.leading=p.depth*(a/log 2) ↔ p.LightPath a) := by
  induction p with
  | marked n c => simp [Path.depth,Path.leading,Path.LightPath]
  | above w n c down ih =>
    have A := local_leading ha ok.2.1 c hb.1
    simp only [Nat.cast_succ] at A
    have B := ih ok.2.2.2 hb.2
    simp only [Path.depth,Path.leading,Path.LightPath,Nat.cast_succ,add_mul,one_mul]
    refine ⟨by linarith [A.1,B.1],?_⟩
    constructor
    · intro H
      have localEq := A.2.mp (by linarith [A.1,B.1])
      exact ⟨localEq.1,localEq.2,B.2.mp (by linarith [A.1,B.1])⟩
    · rintro ⟨h1,hL,hP⟩; rw [A.2.mpr ⟨h1,hL⟩,B.2.mpr hP,add_comm]

/-- The least possible coefficient is a/log 2; equality forces and suffices
that every ancestor have exactly one off-path child, itself an a-weight leaf. -/
theorem leading_equality {a : ℝ} (ha : 0<a) (p : Path) (hp : 0<p.depth)
    (ok : p.Admissible) (hb : p.Bounded a) :
    a/log 2 ≤ p.leading/p.depth ∧ (p.leading/p.depth=a/log 2 ↔ p.LightPath a) := by
  have d : (0:ℝ)<p.depth := by exact_mod_cast hp
  have h := path_leading ha p ok hb
  rw [le_div_iff₀ d,div_eq_iff d.ne',mul_comm (a/log 2)]
  exact h

theorem unscaled_limit (p : Path) (ok : p.Admissible) (hp : 0<p.depth) :
    Tendsto (fun W : ℝ => (p.tree W).score) atTop (𝓝 0) := by
  have l : Tendsto (fun W : ℝ => log W/W) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have v := (score_limit p ok hp).mul l
  simp only [mul_zero] at v
  apply v.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with W hw
  have hW : 0<W := zero_lt_one.trans hw
  have hl := (log_pos hw).ne'
  change (W/log W*(p.tree W).score)*(log W/W)=(p.tree W).score
  field_simp

/-- Finite-family uniformity: eventually every nonroot candidate is worse
for maximization than any specified positive constant root score. -/
theorem root_beats_nonroots {ι : Type*} [Finite ι] (p : ι → Path)
    (ok : ∀ i, (p i).Admissible) (hp : ∀ i, 0<(p i).depth)
    (root : ℝ) (hr : 0<root) :
    ∀ᶠ W : ℝ in atTop, ∀ i, ((p i).tree W).score < root :=
  Filter.eventually_all.mpr (fun i => (unscaled_limit (p i) (ok i) (hp i)).eventually_lt_const hr)

/-- Any available tight candidate strictly beats all nontight positive-depth
candidates for minimization once W is large enough; ties are retained. -/
theorem tight_beats_nontight {ι : Type*} [Finite ι] {a : ℝ} (ha : 0<a)
    (p : ι → Path) (ok : ∀ i, (p i).Admissible) (hp : ∀ i, 0<(p i).depth)
    (hb : ∀ i, (p i).Bounded a) (i : ι) (hi : (p i).LightPath a) :
    ∀ᶠ W : ℝ in atTop, ∀ j, ¬ (p j).LightPath a → ((p i).tree W).score < ((p j).tree W).score := by
  apply Filter.eventually_all.mpr
  intro j
  by_cases hj : (p j).LightPath a
  · exact Filter.Eventually.of_forall fun _ h => (h hj).elim
  have A := leading_equality ha (p i) (hp i) (ok i) (hb i)
  have B := leading_equality ha (p j) (hp j) (ok j) (hb j)
  have strict : (p i).leading/(p i).depth < (p j).leading/(p j).depth := by
    rw [A.2.mpr hi]; exact lt_of_le_of_ne B.1 (Ne.symm (mt B.2.mp hj))
  have v := (score_limit (p i) (ok i) (hp i)).eventually_lt (score_limit (p j) (ok j) (hp j)) strict
  filter_upwards [v,eventually_gt_atTop (1:ℝ)] with W h hw _
  exact (mul_lt_mul_left (div_pos (zero_lt_one.trans hw) (log_pos hw))).mp h

end Research.DominantAncestor
