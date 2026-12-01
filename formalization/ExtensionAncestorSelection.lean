import ExtensionDominantAncestor
import ExtensionMatchingBridge
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! E02, secondary asymptotics in the unique-lightest-leaf configuration. -/
noncomputable section
namespace Research.DominantAncestor.Selection
open ExtensionExtrema CloneTree Real Filter Finset Set
open scoped Topology

/-- The ordinary root r has a single light leaf and the marked internal
child. The latter's children are kept as their actual weighted trees. -/
structure Shallow where
  root : ℝ
  n : ℕ
  children : Fin n → CloneTree

def Shallow.sub (s : Shallow) (W : ℝ) := CloneTree.node W s.n s.children
def Shallow.tree (s : Shallow) (a W : ℝ) :=
  CloneTree.node s.root 2 ![s.sub W,CloneTree.node a 0 Fin.elim0]
def Shallow.C (s : Shallow) := (s.sub 0).mass
def Shallow.A (s : Shallow) := (s.sub 0).num
def Shallow.B (s : Shallow) := (s.sub 0).den

theorem parts (s : Shallow) (a W : ℝ) :
    (s.tree a W).num=(h ((W+s.C)+a)-h (W+s.C)-h a)/log 2+s.A ∧
    (s.tree a W).den=W+s.C+a+s.B := by
  have hm : (s.sub W).mass=W+s.C := by simp [Shallow.sub,Shallow.C,mass]
  have hn : (s.sub W).num=s.A := rfl
  have hd : (s.sub W).den=s.B := rfl
  simp only [Shallow.tree,num,den,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    hm,hn,hd,mass,univ_eq_empty,sum_empty,add_zero,h,Nat.cast_ofNat,mul_zero,zero_mul,
    sub_zero,zero_div]
  constructor <;> ring_nf

private def curve (s : Shallow) {a : ℝ} (ha : 0<a) (hc : 0≤s.C) (hb : 0≤s.B) :
    HeavyLimit.Curve where
  slope := a/log 2
  constant := (a-h a)/log 2+s.A
  depth := s.C+a+s.B
  bound := ((s.C+a)^2+s.C^2)/log 2
  normalized W := (s.tree a W).num
  slope_pos := div_pos ha (log_pos (by norm_num))
  depth_nonneg := by linarith
  estimate W hw := by
    let er := HeavyLimit.err W
    have z (u : ℝ) (hu : 0≤u) : |W*er u| ≤ u^2 := by
      have e := HeavyLimit.err_bounds hw hu
      simpa [er,abs_of_nonneg (mul_nonneg hw.le e.1)] using e.2
    have E : W*((s.tree a W).num-a/log 2*log W-((a-h a)/log 2+s.A)) =
        (W*er (s.C+a)-W*er s.C)/log 2 := by
      rw [(parts s a W).1]
      dsimp [er,HeavyLimit.err]
      change W*((h (W+s.C+a)-h (W+s.C)-h a)/log 2+s.A-a/log 2*log W-((a-h a)/log 2+s.A)) =
        (W*(h (W+(s.C+a))-h W-(s.C+a)*(log W+1))-W*(h (W+s.C)-h W-s.C*(log W+1)))/log 2
      rw [←add_assoc W s.C a]; ring
    rw [E,abs_div,abs_of_pos (log_pos (by norm_num) : 0<log (2:ℝ))]
    exact div_le_div_of_nonneg_right ((abs_sub ..).trans
      (add_le_add (z _ (by linarith)) (z _ hc))) (log_pos (by norm_num)).le

private theorem curve_score (s : Shallow) {a : ℝ} (ha : 0<a) (hc : 0≤s.C)
    (hb : 0≤s.B) (W : ℝ) : (curve s ha hc hb).value W=(s.tree a W).score := by
  simp only [HeavyLimit.Curve.value,curve,score,(parts s a W).2]; ring

/-- Differences in the true internal numerator determine the next asymptotic
order even when the two roots and descendant masses differ. -/
theorem smaller_numerator {s t : Shallow} {a : ℝ} (ha : 0<a)
    (sc : 0≤s.C) (sb : 0≤s.B) (tc : 0≤t.C) (tb : 0≤t.B) (hA : s.A<t.A) :
    ∀ᶠ W : ℝ in atTop, (s.tree a W).score < (t.tree a W).score := by
  simpa only [curve_score] using HeavyLimit.eventually_less (curve s ha sc sb) (curve t ha tc tb)
    (Or.inr (Or.inl ⟨rfl,by change _+s.A<_+t.A; linarith⟩))

private theorem larger_depth {s t : Shallow} {a : ℝ} (ha : 0<a)
    (sc : 0≤s.C) (sb : 0≤s.B) (tc : 0≤t.C) (tb : 0≤t.B)
    (hc : s.C=t.C) (hA : s.A=t.A) (hB : t.B<s.B) :
    ∀ᶠ W : ℝ in atTop, (s.tree a W).score < (t.tree a W).score := by
  simpa only [curve_score] using HeavyLimit.eventually_less (curve s ha sc sb) (curve t ha tc tb)
    (Or.inr (Or.inr ⟨rfl,by change _+s.A=_+t.A; rw [hA],by change t.C+a+t.B<s.C+a+s.B; linarith⟩))

theorem tied_exact {s t : Shallow} (hc : s.C=t.C) (hA : s.A=t.A) (hB : s.B=t.B)
    (a W : ℝ) : (s.tree a W).score=(t.tree a W).score := by
  rw [score,score,(parts s a W).1,(parts t a W).1,(parts s a W).2,(parts t a W).2,hc,hA,hB]

/-- An entropy increment grows strictly with the receiving mass at a fork
whenever at least one positive side subtree is present. -/
private theorem receiving_strict {s : ℝ} (hs : 0<s) :
    StrictMonoOn (fun x : ℝ => h (x+s)-h x) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact ((continuous_mul_log.comp (continuous_id.add continuous_const)).sub continuous_mul_log).continuousOn
  · intro x hx
    have hx' : 0<x := interior_subset hx
    have hxS := add_pos hx' hs
    have hd := ((hasDerivAt_mul_log hxS.ne').comp x ((hasDerivAt_id x).add_const s)).sub
      (hasDerivAt_mul_log hx'.ne')
    change 0<deriv (fun z : ℝ => (z+s)*log (z+s)-z*log z) x
    simp only [id_eq, Function.comp_apply, one_mul, mul_one] at hd
    rw [hd.deriv]
    linarith [log_lt_log hx' (by linarith : x < x+s)]

/-- A chosen descendant can have its own weight replaced. No change of
descendant order is required: the variable child is explicitly indexed. -/
def PositiveForks : Path → Prop
  | .marked _ c => ∀ i, 0≤(c i).mass
  | .above w n c p => 0≤w ∧ 1≤n ∧ (∀ i, 0<(c i).mass) ∧ PositiveForks p

private theorem path_mass (p : Path) (u : ℝ) : (p.tree u).mass=u+(p.tree 0).mass := by
  induction p with
  | marked n c => simp [Path.tree,mass]
  | above w n c p ih => simp [Path.tree,mass,Fin.sum_univ_succ,ih]; ring

private theorem pos_offset (p : Path) (ok : PositiveForks p) : 0≤(p.tree 0).mass := by
  induction p with
  | marked n c => exact add_nonneg le_rfl (sum_nonneg (fun i _ => ok i))
  | above w n c p ih =>
    simp only [Path.tree,mass,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    exact add_nonneg ok.1 (add_nonneg (ih ok.2.2.2) (sum_nonneg (fun i _ => (ok.2.2.1 i).le)))

/-- Replacing a nonroot self-weight by a larger weight strictly increases
the true entropy numerator. Replacing the subtree root leaves it constant. -/
theorem nonroot_numerator_strict (p : Path) (ok : PositiveForks p) {u v : ℝ}
    (hu : 0<u) (huv : u<v) :
    (p.tree u).num ≤ (p.tree v).num ∧ (0<p.depth → (p.tree u).num < (p.tree v).num) := by
  induction p with
  | marked n c => simp [Path.tree,num,Path.depth]
  | above w n c p ih =>
    haveI : Nonempty (Fin n) := ⟨⟨0,ok.2.1⟩⟩
    let s := ∑ i, (c i).mass
    have hs : 0<s := sum_pos (fun i _ => ok.2.2.1 i) univ_nonempty
    have hp := pos_offset p ok.2.2.2
    have hu' : 0<(p.tree u).mass := by rw [path_mass p u]; linarith
    have huv' : (p.tree u).mass < (p.tree v).mass := by rw [path_mass p u,path_mass p v]; linarith
    have raw := receiving_strict hs hu' (hu'.trans huv') huv'
    have logpos : 0<log (n+1:ℕ) := log_pos (by have := ok.2.1; exact_mod_cast (show 1 < n+1 by omega))
    have hi := (ih ok.2.2.2).1
    have inc : (h ((p.tree u).mass+s)-(h (p.tree u).mass+∑ i, h (c i).mass))/log (n+1:ℕ) <
        (h ((p.tree v).mass+s)-(h (p.tree v).mass+∑ i, h (c i).mass))/log (n+1:ℕ) := by
      apply (div_lt_div_iff_of_pos_right logpos).2
      dsimp only at raw; linarith
    have full := add_lt_add_of_lt_of_le inc
      (add_le_add_right hi (∑ j, (c j).num))
    simp only [Path.tree,num,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    exact ⟨full.le,fun _ => full⟩

abbrev Roles := Multiset ℝ × Multiset ℝ
def internalRole (x : ℝ) : Roles := ({x},0)
def leafRole (x : ℝ) : Roles := (0,{x})

/-- Internal and leaf inventories, counting every repeated weight. -/
def roles : CloneTree → Roles
  | .node w n c => (if n=0 then leafRole w else internalRole w)+∑ i, roles (c i)

def Good : CloneTree → Prop
  | .node w n c => 0<w ∧ n≠1 ∧ ∀ i, Good (c i)

private theorem good_mass {t : CloneTree} (h : Good t) : 0<t.mass := by
  induction t with
  | node w n c ih => exact add_pos_of_pos_of_nonneg h.1 (sum_nonneg (fun i _ => (ih i (h.2.2 i)).le))

private theorem good_den {t : CloneTree} (h : Good t) : 0≤t.den := by
  induction t with
  | node w n c ih =>
    exact add_nonneg (sum_nonneg (fun i _ => (good_mass (h.2.2 i)).le))
      (sum_nonneg (fun i _ => ih i (h.2.2 i)))

private theorem sum_update {α β M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (F : β → M) (c : α → β) (i : α) (u : β) :
    ∑ j, F (Function.update c i u j) = F u + ∑ j ∈ Finset.univ.erase i, F (c j) := by
  rw [←Finset.sum_erase_add _ _ (mem_univ i),Function.update_self,add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]

private theorem sum_original {α β M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (F : β → M) (c : α → β) (i : α) :
    ∑ j, F (c j) = F (c i) + ∑ j ∈ Finset.univ.erase i, F (c j) := by
  rw [←Finset.sum_erase_add _ _ (mem_univ i),add_comm]

private theorem change_child {n : ℕ} {c : Fin n → CloneTree} (hn : 2≤n)
    (w : ℝ) (hg : ∀ i, Good (c i)) (i : Fin n) (u : CloneTree) (hu : Good u)
    (hm : u.mass < (c i).mass) (hA : u.num ≤ (c i).num) :
    let t := CloneTree.node w n (Function.update c i u)
    t.mass < (CloneTree.node w n c).mass ∧ t.num < (CloneTree.node w n c).num := by
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j,hj⟩ := exists_ne i
  let S := ∑ k ∈ Finset.univ.erase i, (c k).mass
  have hs : 0<S := sum_pos (fun k _ => good_mass (hg k)) ⟨j,mem_erase.mpr ⟨hj,mem_univ j⟩⟩
  have raw := receiving_strict hs (good_mass hu) (good_mass (hg i)) hm
  have hl : 0<log n := log_pos (by exact_mod_cast (show 1<n by omega))
  simp only [mass,num,sum_update]
  rw [sum_update (fun z : CloneTree => h z.mass) c i u, sum_original mass c i,sum_original (fun z => h z.mass) c i,sum_original num c i]
  dsimp only [S] at raw
  constructor
  · linarith
  · have H := (div_lt_div_iff_of_pos_right hl).mpr
      (show h (u.mass+S)-(h u.mass+∑ j∈Finset.univ.erase i,h (c j).mass) <
        h ((c i).mass+S)-(h (c i).mass+∑ j∈Finset.univ.erase i,h (c j).mass) by
          dsimp [S]; linarith only [raw])
    dsimp only [S] at H
    linarith only [H,hA]

private theorem role_update {n : ℕ} {c : Fin n → CloneTree} (w M r : ℝ) (i : Fin n)
    {u : CloneTree} (h : roles u+internalRole M=roles (c i)+internalRole r) :
    roles (.node w n (Function.update c i u))+internalRole M =
      roles (.node w n c)+internalRole r := by
  simp only [roles,sum_update]
  rw [sum_original roles c i]
  calc _ = (if n=0 then leafRole w else internalRole w) +
            (roles u+internalRole M)+(∑ j∈Finset.univ.erase i,roles (c j)) := by abel
       _ = _ := by rw [h]; abel

private theorem good_update {n : ℕ} {c : Fin n → CloneTree} (hg : ∀ i, Good (c i))
    (i : Fin n) {u : CloneTree} (hu : Good u) (j : Fin n) :
    Good (Function.update c i u j) := by
  by_cases e : j=i
  · subst j; simpa using hu
  · rw [Function.update_of_ne e]; exact hg j

private theorem lower_internal (t : CloneTree) (hg : Good t) {M r : ℝ}
    (hr : 0<r) (hMr : r<M) (member : M ∈ (roles t).1) :
    ∃ u, Good u ∧ roles u+internalRole M=roles t+internalRole r ∧
      u.mass<t.mass ∧ u.num≤t.num := by
  induction t with
  | node w n c ih =>
    by_cases hn : n=0
    · subst n; simp [roles,leafRole] at member
    have hn' : 2≤n := by have := hg.2.1; omega
    have split : (roles (.node w n c)).1 = {w} + ∑ i, (roles (c i)).1 := by
      simp [roles,hn,internalRole,Prod.fst_sum]
    rw [split,Multiset.mem_add] at member
    rcases member with own | sub
    · have he : M=w := Multiset.mem_singleton.mp own
      subst w
      refine ⟨.node r n c,⟨hr,hg.2⟩,?_,?_,le_rfl⟩
      · simp only [roles,if_neg hn]; abel
      · simp only [mass]; linarith
    · obtain ⟨i,_,hi⟩ := (Finset.mem_sum (f:=fun j => (roles (c j)).1) Finset.univ M).mp sub
      obtain ⟨u,hu,inv,hm,hnm⟩ := ih i (hg.2.2 i) hi
      have h := change_child hn' w hg.2.2 i u hu hm hnm
      exact ⟨.node w n (Function.update c i u),⟨hg.1,hg.2.1,good_update hg.2.2 i hu⟩,
        role_update w M r i inv,h.1,h.2.le⟩

def Shallow.inventory (s : Shallow) := internalRole s.root+∑ i, roles (s.children i)
def Shallow.valid (s : Shallow) := 0<s.root ∧ 2≤s.n ∧ ∀ i, Good (s.children i)

private theorem inv_fst (s : Shallow) :
    s.inventory.1={s.root}+∑ i, (roles (s.children i)).1 := by
  simp [Shallow.inventory,internalRole,Prod.fst_sum]

/-- Every too-light ordinary root can actually be swapped with a heavier
internal node. This preserves leaf and internal inventories separately and
strictly reduces A(U) on the new feasible shallow tree. -/
theorem promote_heavier (s : Shallow) (hg : s.valid) {M : ℝ}
    (member : M ∈ s.inventory.1) (hM : s.root<M) :
    ∃ t : Shallow, t.valid ∧ t.inventory=s.inventory ∧ t.root=M ∧ t.A<s.A := by
  rw [inv_fst,Multiset.mem_add] at member
  rcases member with own | sub
  · exact (hM.ne' (Multiset.mem_singleton.mp own)).elim
  · obtain ⟨i,_,hi⟩ := (Finset.mem_sum (f:=fun j => (roles (s.children j)).1) Finset.univ M).mp sub
    obtain ⟨u,hu,inv,hm,hn⟩ := lower_internal _ (hg.2.2 i) hg.1 hM hi
    let t : Shallow := ⟨M,s.n,Function.update s.children i u⟩
    have H := change_child hg.2.1 0 hg.2.2 i u hu hm hn
    refine ⟨t,⟨hg.1.trans hM,hg.2.1,good_update hg.2.2 i hu⟩,?_,rfl,H.2⟩
    dsimp [Shallow.inventory,t]
    rw [sum_update,sum_original roles s.children i]
    calc _ = (roles u+internalRole M) + (∑ j∈Finset.univ.erase i,roles (s.children j)) := by abel
         _ = _ := by rw [inv]; abel

private def forgetRoles : Roles →+ Multiset ℝ where
  toFun x := x.1+x.2
  map_zero' := by simp
  map_add' x y := by simp; abel

private theorem bag_of_roles (t : CloneTree) : forgetRoles (roles t)=Matching.inventory t := by
  induction t with
  | node w n c ih =>
    simp only [roles,map_add,map_sum,ih,Matching.inventory]
    congr 1
    split_ifs <;> simp [forgetRoles,leafRole,internalRole]

def Shallow.packed (s : Shallow) := CloneTree.node s.root s.n s.children

private theorem packed_bag (s : Shallow) : Matching.inventory s.packed=forgetRoles s.inventory := by
  simp [Shallow.packed,Shallow.inventory,Matching.inventory,bag_of_roles,internalRole]
  rfl

private theorem packed_inj : Function.Injective Shallow.packed := by
  rintro ⟨r,n,c⟩ ⟨r',n',c'⟩ hh
  cases hh; rfl

private def boundedNodes (ws : Finset ℝ) (K : ℕ) : ℕ → Finset CloneTree
  | 0 => ∅
  | d+1 => by
    classical
    let sub := boundedNodes ws K d
    exact (Finset.range (K+1)).biUnion fun n =>
      Finset.univ.image (fun p : ws × (Fin n → sub) => CloneTree.node p.1 n (fun i => p.2 i))

private theorem in_nodes (ws : Finset ℝ) (K d : ℕ) (t : CloneTree)
    (hd : (Matching.inventory t).card≤d) (hk : d≤K)
    (hw : ∀ w∈Matching.inventory t, w∈ws) : t ∈ boundedNodes ws K d := by
  classical
  have hcard (u : CloneTree) : 1 ≤ (Matching.inventory u).card := by
    cases u; simp [Matching.inventory]
  induction d generalizing t with
  | zero => exact (by have := hcard t; omega : False).elim
  | succ d ih =>
    cases t with
    | node w n c =>
      simp only [Matching.inventory,Multiset.card_add,Multiset.card_singleton,Multiset.card_sum] at hd
      have kbound : n≤∑ i, (Matching.inventory (c i)).card := by
        simpa using sum_le_sum (fun i (_:i∈Finset.univ) => hcard (c i))
      have hnode (i : Fin n) : c i ∈ boundedNodes ws K d := by
        have bound := single_le_sum (fun j _ => Nat.zero_le (Matching.inventory (c j)).card) (mem_univ i)
        apply ih _ (by omega) (by omega)
        intro v hv
        apply hw
        simp only [Matching.inventory,Multiset.mem_add,Finset.mem_sum,mem_univ,true_and]
        exact Or.inr ⟨i,mem_univ i,hv⟩
      have root : w∈ws := hw _ (by simp [Matching.inventory])
      exact Finset.mem_biUnion.mpr ⟨n,mem_range.mpr (by omega),mem_image.mpr
        ⟨(⟨w,root⟩,fun i => ⟨c i,hnode i⟩),mem_univ _,rfl⟩⟩

abbrev Candidate (R : Roles) := {s : Shallow // s.valid ∧ s.inventory=R}

private theorem finite_candidates (R : Roles) : Finite (Candidate R) := by
  classical
  let ws := (forgetRoles R).toFinset
  let K := (forgetRoles R).card
  let E := boundedNodes ws K K
  have mem (s : Candidate R) : s.val.packed∈E := by
    have eq := (packed_bag s.val).trans (congrArg forgetRoles s.property.2)
    exact in_nodes ws K K _ (by rw [eq]) le_rfl (fun x h => Multiset.mem_toFinset.mpr (eq ▸ h))
  exact Finite.of_injective (fun s : Candidate R => (⟨s.val.packed,mem s⟩ : E))
    (fun _ _ eq => Subtype.ext (packed_inj (congrArg Subtype.val eq)))

open private Research.Matching.actual_mass from ExtensionMatchingBridge

private theorem same_C {R : Roles} (s t : Candidate R) (hroot : s.val.root=t.val.root) :
    s.val.C=t.val.C := by
  have bags : Matching.inventory s.val.packed=Matching.inventory t.val.packed := by
    rw [packed_bag,packed_bag,s.property.2,t.property.2]
  have m : s.val.packed.mass=t.val.packed.mass := by
    rw [Research.Matching.actual_mass, Research.Matching.actual_mass, bags]
  simpa [Shallow.packed,mass,Shallow.C,Shallow.sub,hroot] using m

private theorem cpos {R : Roles} (s : Candidate R) : 0 ≤ s.val.C := by
  simpa [Shallow.C,Shallow.sub,mass] using sum_nonneg
    (fun i (_:i∈Finset.univ) => (good_mass (s.property.1.2.2 i)).le)

private theorem bpos {R : Roles} (s : Candidate R) : 0 ≤ s.val.B := by
  change 0 ≤ (∑ i, (s.val.children i).mass)+∑ i, (s.val.children i).den
  exact add_nonneg (sum_nonneg (fun i _ => (good_mass (s.property.1.2.2 i)).le))
    (sum_nonneg (fun i _ => good_den (s.property.1.2.2 i)))

private theorem root_mem {R : Roles} (s : Candidate R) : s.val.root∈R.1 := by
  have hlocal : s.val.root ∈ s.val.inventory.1 := by rw [inv_fst]; simp
  simpa only [s.property.2] using hlocal

def Selected {R : Roles} (s : Candidate R) : Prop :=
  (∀ x∈R.1, x≤s.val.root) ∧
  (∀ t : Candidate R, t.val.root=s.val.root → s.val.A≤t.val.A) ∧
  (∀ t : Candidate R, t.val.root=s.val.root → t.val.A=s.val.A → t.val.B≤s.val.B)

/-- For a single finite threshold, every shallow realization of the specified
multisets is a minimum exactly when it has a largest ordinary root, least
A(U) among these roots, and greatest B(U) among the remaining ties. -/
theorem secondary_classification (R : Roles) {a : ℝ} (ha : 0<a) :
    ∀ᶠ W : ℝ in atTop, ∀ s : Candidate R,
      (∀ t : Candidate R, (s.val.tree a W).score≤(t.val.tree a W).score) ↔ Selected s := by
  classical
  letI := finite_candidates R
  have comparison : ∀ᶠ W : ℝ in atTop, ∀ s t : Candidate R,
      (s.val.A<t.val.A → (s.val.tree a W).score<(t.val.tree a W).score) ∧
      (s.val.root=t.val.root → s.val.A=t.val.A → t.val.B<s.val.B →
        (s.val.tree a W).score<(t.val.tree a W).score) := by
    apply Filter.eventually_all.mpr; intro s; apply Filter.eventually_all.mpr; intro t
    apply Filter.Eventually.and
    · by_cases h : s.val.A<t.val.A
      · exact (smaller_numerator ha (cpos s) (bpos s) (cpos t) (bpos t) h).mono (fun _ H _ => H)
      · exact Filter.Eventually.of_forall fun _ e => (h e).elim
    · by_cases k : s.val.root=t.val.root ∧ s.val.A=t.val.A ∧ t.val.B<s.val.B
      · exact (larger_depth ha (cpos s) (bpos s) (cpos t) (bpos t)
          (same_C s t k.1) k.2.1 k.2.2).mono (fun _ H _ _ _ => H)
      · exact Filter.Eventually.of_forall fun _ x y z => (k ⟨x,y,z⟩).elim
  filter_upwards [comparison] with W order
  intro s
  constructor
  · intro optimal
    refine ⟨?_,?_,?_⟩
    · intro M hm; apply le_of_not_gt; intro heavy
      obtain ⟨u,hg,hinv,_,hA⟩ := promote_heavier s.val s.property.1 (by simpa only [s.property.2] using hm) heavy
      let t : Candidate R := ⟨u,hg,hinv.trans s.property.2⟩
      exact (not_lt_of_ge (optimal t)) ((order t s).1 hA)
    · intro t _; apply le_of_not_gt; intro small
      exact (not_lt_of_ge (optimal t)) ((order t s).1 small)
    · intro t hr hA; apply le_of_not_gt; intro deep
      exact (not_lt_of_ge (optimal t)) ((order t s).2 hr hA deep)
  · rintro ⟨maximal,amin,bmax⟩ t
    have largest := maximal _ (root_mem t)
    rcases largest.lt_or_eq with lighter | equal
    · obtain ⟨u,hg,hinv,hu,hA⟩ := promote_heavier t.val t.property.1
        (by simpa only [t.property.2] using root_mem s) lighter
      let v : Candidate R := ⟨u,hg,hinv.trans t.property.2⟩
      exact ((order s t).1 ((amin v hu).trans_lt hA)).le
    · rcases (amin t equal).lt_or_eq with small | tied
      · exact ((order s t).1 small).le
      · rcases (bmax t equal tied.symm).lt_or_eq with deep | even
        · exact ((order s t).2 equal.symm tied deep).le
        · exact (tied_exact (same_C s t equal.symm) tied even.symm a W).le

/-- All ordinary role weights of a marked tree, omitting the variable W. -/
def pathRoles : Path → Roles
  | .marked _ c => ∑ i, roles (c i)
  | .above w _ c p => internalRole w + ∑ i, roles (c i) + pathRoles p

def pathValid : Path → Prop
  | .marked n c => 2≤n ∧ ∀ i, Good (c i)
  | .above w n c p => 0<w ∧ 1≤n ∧ (∀ i, Good (c i)) ∧ pathValid p

abbrev AllTrees (R : Roles) (a : ℝ) :=
  {p : Path // pathValid p ∧ pathRoles p=R+leafRole a}

private theorem path_admissible (p : Path) (H : pathValid p) : p.Admissible := by
  induction p with
  | marked n c => exact fun i => (good_mass (H.2 i)).le
  | above w n c p ih => exact ⟨H.1.le,H.2.1,fun i => (good_mass (H.2.2.1 i)).le,ih H.2.2.2⟩

private theorem rooted_bag (p : Path) : Matching.inventory (p.tree 0)={0}+forgetRoles (pathRoles p) := by
  induction p with
  | marked n c => simp [Path.tree,Matching.inventory,pathRoles,bag_of_roles]
  | above w n c p ih =>
    simp only [Path.tree,Matching.inventory,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
      pathRoles,map_add,map_sum,bag_of_roles,ih]
    have x : forgetRoles (internalRole w)={w} := by simp [forgetRoles,internalRole]
    rw [x]; abel

private theorem path_injective (p q : Path) (hp : pathValid p) (hq : pathValid q)
    (eq : p.tree 0=q.tree 0) : p=q := by
  induction p generalizing q with
  | marked n c =>
    cases q with
    | marked k e => injection eq with _ hn he; subst k; cases he; rfl
    | above w n d p => have h := hq.1; injection eq with hw; linarith
  | above r n c p ih =>
    cases q with
    | marked k e => have h := hp.1; injection eq with hw; linarith
    | above w k e q =>
      injection eq with hr hk he
      subst w
      have hnk : n=k := by omega
      subst k
      have F := eq_of_heq he
      have hzero := congrFun F (0:Fin (n+1))
      have pd := ih q hp.2.2.2 hq.2.2.2 (by simpa using hzero)
      have hd : c=e := funext fun j => by simpa using congrFun F j.succ
      rw [pd,hd]

private theorem finite_all (R : Roles) (a : ℝ) : Finite (AllTrees R a) := by
  classical
  let bag : Multiset ℝ := {0}+forgetRoles (R+leafRole a)
  let E := boundedNodes bag.toFinset bag.card bag.card
  have mem (p : AllTrees R a) : p.val.tree 0∈E := by
    have eq : Matching.inventory (p.val.tree 0)=bag := by rw [rooted_bag,p.property.2]
    exact in_nodes _ _ _ _ (by rw [eq]) le_rfl (fun x h => Multiset.mem_toFinset.mpr (eq ▸ h))
  exact Finite.of_injective (fun p : AllTrees R a => (⟨p.val.tree 0,mem p⟩ : E))
    (fun p q eq => Subtype.ext (path_injective p.val q.val p.property.1 q.property.1
      (congrArg Subtype.val eq)))

private theorem all_background (t : CloneTree) (hg : Good t) {a : ℝ}
    (hl : ∀ x∈(roles t).2,a≤x) : Background a t := by
  induction t with
  | node w n c ih =>
    refine ⟨hg.1,?_,?_⟩
    · rintro rfl
      exact hl w (by simp [roles,leafRole])
    · intro i
      apply ih i (hg.2.2 i)
      intro x hx
      apply hl
      simp only [roles,Prod.snd_add,Prod.snd_sum,Multiset.mem_add,Finset.mem_sum]
      exact Or.inr ⟨i,mem_univ i,hx⟩

private theorem sides_bounded (p : Path) (hv : pathValid p) {a : ℝ}
    (hl : ∀ x∈(pathRoles p).2, a≤x) : p.Bounded a := by
  induction p with
  | marked n c => trivial
  | above w n c p ih =>
    simp only [pathRoles,Prod.snd_add,Prod.snd_sum,internalRole,zero_add,
      Multiset.mem_add, Finset.mem_sum] at hl
    exact ⟨fun i => all_background (c i) (hv.2.2.1 i) (fun x hx => hl x (.inl ⟨i,mem_univ i,hx⟩)),
      ih hv.2.2.2 (fun x hx => hl x (.inr hx))⟩

private theorem light_role {t : CloneTree} {a : ℝ} (ht : LightLeaf a t) :
    t=.node a 0 Fin.elim0 ∧ roles t=leafRole a := by
  cases t with
  | node w n c =>
    obtain ⟨rfl,rfl⟩ := ht
    have hc : c=Fin.elim0 := Subsingleton.elim _ _
    simp [hc,roles]

private theorem tight_depth (p : Path) (a : ℝ) (hL : p.LightPath a) :
    p.depth ≤ (pathRoles p).2.count a := by
  classical
  induction p with
  | marked n c => simp [Path.depth]
  | above w n c p ih =>
    obtain ⟨h1,hl,hp⟩ := hL
    subst n
    have hi := ih hp
    simpa [Path.depth,pathRoles,internalRole,Fin.sum_univ_one,(light_role (hl 0)).2,leafRole,
      Nat.add_comm] using Nat.add_le_add_right hi 1

def asPath (s : Shallow) (a : ℝ) : Path :=
  .above s.root 1 (fun _ => .node a 0 Fin.elim0) (.marked s.n s.children)

private theorem asPath_score (s : Shallow) (a W : ℝ) :
    ((asPath s a).tree W).score=(s.tree a W).score := by
  have he (t : CloneTree) : Fin.cons t (fun _ : Fin 1 => CloneTree.node a 0 Fin.elim0) =
      ![t,CloneTree.node a 0 Fin.elim0] := by funext i; fin_cases i <;> rfl
  simp [asPath,Path.tree,Shallow.tree,Shallow.sub,he]

private def embed {R : Roles} (s : Candidate R) {a : ℝ} (ha : 0<a) : AllTrees R a :=
  ⟨asPath s.val a,⟨s.property.1.1,by decide,fun _ => ⟨ha,by decide,fun i => i.elim0⟩,
    s.property.1.2.1,s.property.1.2.2⟩,by
    simp only [asPath,pathRoles,Fin.sum_univ_one,roles,if_pos rfl,univ_eq_empty,sum_empty,add_zero]
    calc _ = s.val.inventory+leafRole a := by simp only [if_true,Shallow.inventory]; abel
         _ = _ := congrArg (fun z => z+leafRole a) s.property.2⟩

private theorem classify_tight {R : Roles} {a : ℝ} (single : a ∉ R.2)
    (p : AllTrees R a) (hp : 0<p.val.depth) (hL : p.val.LightPath a) :
    ∃ s : Candidate R, p.val=asPath s.val a := by
  classical
  have depth := tight_depth p.val a hL
  rw [p.property.2] at depth
  simp only [Prod.snd_add,leafRole,Multiset.count_add,Multiset.count_singleton_self,
    Multiset.count_eq_zero.mpr single, zero_add] at depth
  obtain ⟨path,hv,hR⟩ := p
  cases path with
  | marked n c => simp [Path.depth] at hp
  | above r n c down =>
    obtain ⟨h1,hl,hP⟩ := hL
    subst n
    have he : c=fun _ => .node a 0 Fin.elim0 := funext fun i => (light_role (hl i)).1
    cases down with
    | above w n' c' p => simp [Path.depth] at depth
    | marked d kids =>
      let s : Shallow := ⟨r,d,kids⟩
      have valid : s.valid := ⟨hv.1,hv.2.2.2.1,hv.2.2.2.2⟩
      have hroles : s.inventory+leafRole a=R+leafRole a := by
        calc _ = pathRoles (.above r 1 c (.marked d kids)) := by
                simp only [Shallow.inventory,s,pathRoles,Fin.sum_univ_one,(light_role (hl 0)).2]
                abel
             _ = _ := hR
      exact ⟨⟨s,valid,add_right_cancel hroles⟩,by simp [he,asPath,s]⟩

private theorem num_good (t : CloneTree) (gt : Good t) : 0≤t.num := by
  induction t with
  | node w n c ih =>
    cases n with
    | zero => simp [num,h]
    | succ k =>
      have cn (i) : 0<(c i).mass := good_mass (gt.2.2 i)
      have kg : 1<k+1 := by have := gt.2.1; omega
      have massle (i) : (c i).mass≤∑ j, (c j).mass := single_le_sum (fun j _ => (cn j).le) (mem_univ i)
      have hraw := sum_le_sum (fun i (_:i∈Finset.univ) => mul_le_mul_of_nonneg_left
        (log_le_log (cn i) (massle i)) (cn i).le)
      rw [←sum_mul] at hraw
      exact add_nonneg (div_nonneg (sub_nonneg.mpr hraw) (log_pos (by exact_mod_cast kg)).le)
        (sum_nonneg (fun i _ => ih i (gt.2.2 i)))

private theorem root_score_pos {n : ℕ} (c : Fin n → CloneTree) (hn : 2≤n)
    (hc : ∀ i, Good (c i)) :
    0<(CloneTree.node 0 n c).score := by
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have cn (i) := good_mass (hc i)
  have less (i : Fin n) : (c i).mass < ∑ j, (c j).mass := by
    obtain ⟨j,hj⟩ := exists_ne i
    exact single_lt_sum hj (mem_univ i) (mem_univ j) (cn j) (fun k _ _ => (cn k).le)
  have hraw := sum_lt_sum_of_nonempty (s:=Finset.univ) univ_nonempty
    (fun i _ => mul_lt_mul_of_pos_left (log_lt_log (cn i) (less i)) (cn i))
  rw [←sum_mul] at hraw
  apply div_pos
  · exact add_pos_of_pos_of_nonneg (div_pos (sub_pos.mpr hraw)
      (log_pos (by exact_mod_cast (show 1<n by omega)))) (sum_nonneg (fun i _ => num_good _ (hc i)))
  · exact add_pos_of_pos_of_nonneg (sum_pos (fun i _ => cn i) univ_nonempty)
      (sum_nonneg (fun i _ => good_den (hc i)))

/-- Across *every* positive, role-preserving tree (arbitrary depth of h,
arbitrary branching), the eventual minima are exactly the shallow
realizations selected by the secondary classification. Inputs need only
have one shallow realization. The first leaf inventory omits the unique
a leaf, so both repeated internal weights and tied optimizing trees survive. -/
theorem global_secondary (R : Roles) {a : ℝ} (ha : 0<a)
    (lowest : ∀ x∈R.2, a<x) (seed : Candidate R) :
    ∀ᶠ W : ℝ in atTop, ∀ p : AllTrees R a,
      (∀ q : AllTrees R a, (p.val.tree W).score≤(q.val.tree W).score) ↔
        ∃ s : Candidate R, p.val=asPath s.val a ∧ Selected s := by
  classical
  letI := finite_all R a
  letI := finite_candidates R
  have singleton : a ∉ R.2 := fun h => (lowest a h).false
  have lb (p : AllTrees R a) : p.val.Bounded a :=
    sides_bounded p.val p.property.1 (fun x hx => by
      rw [p.property.2] at hx
      simp only [Prod.snd_add,leafRole,Multiset.mem_add,Multiset.mem_singleton] at hx
      exact hx.elim (fun h => (lowest x h).le) (fun h => h ▸ le_rfl))
  have light (s : Candidate R) : (asPath s.val a).LightPath a :=
    ⟨rfl,fun _ => ⟨rfl,rfl⟩,trivial⟩
  have eliminate : ∀ᶠ W : ℝ in atTop, ∀ (s : Candidate R) (p : AllTrees R a),
      (¬ ∃ t : Candidate R, p.val=asPath t.val a) →
      (s.val.tree a W).score<(p.val.tree W).score := by
    apply Filter.eventually_all.mpr; intro s
    apply Filter.eventually_all.mpr; intro p
    by_cases inside : ∃ t : Candidate R, p.val=asPath t.val a
    · exact Filter.Eventually.of_forall fun _ h => (h inside).elim
    have sp : (asPath s.val a).Admissible := path_admissible _ (embed s ha).property.1
    have sd : 0<(asPath s.val a).depth := by simp [asPath,Path.depth]
    by_cases hp : 0<p.val.depth
    · have bad : ¬p.val.LightPath a := fun h => inside (classify_tight singleton p hp h)
      have cs := leading_equality ha (asPath s.val a) sd sp (lb (embed s ha))
      have cp := leading_equality ha p.val hp (path_admissible _ p.property.1) (lb p)
      have strict : (asPath s.val a).leading/(asPath s.val a).depth<p.val.leading/p.val.depth :=
        by rw [cs.2.mpr (light s)]; exact lt_of_le_of_ne cp.1 (Ne.symm (mt cp.2.mp bad))
      have ev := (score_limit _ sp sd).eventually_lt (score_limit _ (path_admissible _ p.property.1) hp) strict
      filter_upwards [ev,eventually_gt_atTop (1:ℝ)] with W hev hw _
      rw [←asPath_score]
      exact (mul_lt_mul_left (div_pos (zero_lt_one.trans hw) (log_pos hw))).mp hev
    · obtain ⟨path,hv,hR⟩ := p
      cases path with
      | above r n c d => simp [Path.depth] at hp
      | marked n c =>
        have pos := root_score_pos c hv.1 hv.2
        have ev := (unscaled_limit _ sp sd).eventually_lt_const pos
        filter_upwards [ev] with W hev _
        simpa only [asPath_score,Path.tree,score_root_independent W 0 n c] using hev
  filter_upwards [eliminate,secondary_classification R ha] with W E sec
  intro p
  constructor
  · intro best
    by_cases inside : ∃ t : Candidate R, p.val=asPath t.val a
    · obtain ⟨s,hs⟩ := inside
      refine ⟨s,hs,(sec s).mp (fun t => ?_)⟩
      have H := best (embed t ha)
      change _ ≤ ((asPath t.val a).tree W).score at H
      simpa only [hs,asPath_score] using H
    · have H := best (embed seed ha)
      change _ ≤ ((asPath seed.val a).tree W).score at H
      rw [asPath_score] at H
      exact ((not_lt_of_ge H) (E seed p inside)).elim
  · rintro ⟨s,hs,selected⟩ q
    rw [hs,asPath_score]
    by_cases inside : ∃ t : Candidate R, q.val=asPath t.val a
    · obtain ⟨t,ht⟩ := inside
      rw [ht,asPath_score]; exact (sec s).mpr selected t
    · exact (E s q inside).le

private def leaf (x : ℝ) := CloneTree.node x 0 Fin.elim0

private theorem leaf_roles (x : ℝ) : roles (leaf x)=leafRole x := by simp [leaf,roles]

private theorem forest_sum (F : List CloneTree) :
    (∑ i : Fin F.length, roles (F.get i))=(F.map roles).sum := by
  rw [← Fin.sum_ofFn]
  change (List.ofFn (roles ∘ F.get)).sum=(F.map roles).sum
  rw [←List.map_ofFn,List.ofFn_get]

/-- Assemble a legal forest for the children of the heavy clone. Each
remaining ordinary internal label consumes one extra leaf beyond two. -/
private theorem build_forest (I L : List ℝ) (hI : ∀ x∈I, 0<x) (hL : ∀ x∈L, 0<x)
    (hsize : I.length+2≤L.length) :
    ∃ F : List CloneTree, 2≤F.length ∧ (∀ t∈F, Good t) ∧
      (F.map roles).sum=((I:Multiset ℝ),(L:Multiset ℝ)) := by
  induction I generalizing L with
  | nil =>
    refine ⟨L.map leaf,by simpa using hsize,?_,?_⟩
    · intro t ht; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
      exact ⟨hL x hx,by decide,fun i => i.elim0⟩
    · clear hsize hL
      induction L with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons,List.sum_cons,leaf_roles,ih,leafRole]
        rfl
  | cons x xs ih =>
    cases L with
    | nil => simp at hsize
    | cons y ys =>
      obtain ⟨F,hn,hg,inv⟩ := ih ys (fun z hz => hI z (by simp [hz]))
        (fun z hz => hL z (by simp [hz])) (by simpa using hsize)
      let u := CloneTree.node x F.length F.get
      have hu : Good u := ⟨hI x (by simp),by omega,fun i => hg _ (List.get_mem ..)⟩
      have invU : roles u=internalRole x+((xs:Multiset ℝ),(ys:Multiset ℝ)) := by
        simp only [u,roles,if_neg (by omega : F.length≠0),forest_sum,inv]
      refine ⟨[leaf y,u],by simp,?_,?_⟩
      · intro t ht
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
        rcases ht with rfl | rfl
        · exact ⟨hL y (by simp),by decide,fun i => i.elim0⟩
        · exact hu
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,leaf_roles,invU,
          leafRole,internalRole,Prod.mk_add_mk,zero_add,add_zero]
        rfl

theorem seed_of_weights {r : ℝ} (I L : List ℝ) (hr : 0<r) (hI : ∀ x∈I, 0<x)
    (hL : ∀ x∈L, 0<x) (hsize : I.length+2≤L.length) :
    Nonempty (Candidate (((r::I : List ℝ):Multiset ℝ),(L:Multiset ℝ))) := by
  obtain ⟨F,hf,hg,inv⟩ := build_forest I L hI hL hsize
  let s : Shallow := ⟨r,F.length,F.get⟩
  refine ⟨⟨s,⟨hr,hf,fun i => hg _ (List.get_mem ..)⟩,?_⟩⟩
  simp [s,Shallow.inventory,internalRole,forest_sum,inv]

/-- Original role-count hypothesis: h and r are two distinct internal
labels; I lists the other interior labels; a is a leaf and L lists the
remaining leaves. Every positive input with L+1 ≥ I+3 is covered. -/
theorem unique_leaf_classification {r a : ℝ} (I L : List ℝ)
    (ha : 0<a) (hr : 0<r) (hI : ∀ x∈I, 0<x) (hL : ∀ x∈L, a<x)
    (hsize : I.length+2≤L.length) :
    let R : Roles := (((r::I : List ℝ):Multiset ℝ),(L:Multiset ℝ))
    ∀ᶠ W : ℝ in atTop, ∀ p : AllTrees R a,
      (∀ q : AllTrees R a, (p.val.tree W).score≤(q.val.tree W).score) ↔
        ∃ s : Candidate R, p.val=asPath s.val a ∧ Selected s := by
  apply global_secondary _ ha
  · exact fun x hx => hL x hx
  · exact (seed_of_weights I L hr hI (fun x hx => ha.trans (hL x hx)) hsize).some

/-- A single W-independent selected realization attains the minimum for
every sufficiently large W and attains the stated limit of that minimum. -/
theorem attained_limit {r a : ℝ} (I L : List ℝ)
    (ha : 0<a) (hr : 0<r) (hI : ∀ x∈I, 0<x) (hL : ∀ x∈L, a<x)
    (hsize : I.length+2≤L.length) :
    let R : Roles := (((r::I : List ℝ):Multiset ℝ),(L:Multiset ℝ))
    ∃ s : Candidate R, Selected s ∧
      (∀ᶠ W : ℝ in atTop, ∀ q : AllTrees R a, (s.val.tree a W).score≤(q.val.tree W).score) ∧
      Tendsto (fun W : ℝ => W/log W*(s.val.tree a W).score) atTop (𝓝 (a/log 2)) := by
  classical
  let R : Roles := (((r::I : List ℝ):Multiset ℝ),(L:Multiset ℝ))
  letI := finite_candidates R
  letI := Fintype.ofFinite (Candidate R)
  obtain ⟨seed⟩ := seed_of_weights I L hr hI (fun x hx => ha.trans (hL x hx)) hsize
  obtain ⟨w,hw⟩ := (secondary_classification R ha).exists
  obtain ⟨s,_,win⟩ := Finset.univ.exists_min_image (fun s : Candidate R => (s.val.tree a w).score)
    ⟨seed,mem_univ _⟩
  have sel := (hw s).mp (fun t => win t (mem_univ t))
  have all := unique_leaf_classification I L ha hr hI hL hsize
  refine ⟨s,sel,?_,?_⟩
  · filter_upwards [all] with W H
    have ev := (H (embed s ha)).mpr ⟨s,rfl,sel⟩
    simpa only [embed,asPath_score] using ev
  · have ad := path_admissible _ (embed s ha).property.1
    have hp : 0<(asPath s.val a).depth := by simp [asPath,Path.depth]
    have ev := score_limit (asPath s.val a) ad hp
    simpa [asPath_score,asPath,Path.leading,Path.depth,leaf,mass] using ev

end Research.DominantAncestor.Selection
