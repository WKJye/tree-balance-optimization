import ExtensionExtrema

/-! E03. Substitute independent local resolutions into the actual CloneTree,
then optimize its Shannon score and compute the soft-trifurcation thresholds. -/
noncomputable section
namespace ExtensionExtrema.Resolution
open CloneTree Real

/-- A child is used as one whole block. All auxiliary vertices carry weight zero. -/
inductive Layout (ι : Type) where
  | hole (i : ι)
  | fork (d : ℕ) (next : Fin d → Layout ι)

def Layout.fill (c : ι → CloneTree) : Layout ι → CloneTree
  | .hole i => c i
  | .fork d g => .node 0 d (fun j => (g j).fill c)

def Layout.fold (v : ι → ℝ) : Layout ι → ℝ
  | .hole i => v i
  | .fork _ g => ∑ j, (g j).fold v

def tip (w : ℝ) : CloneTree := .node w 0 Fin.elim0

private theorem fill_parts (L : Layout ι) (c : ι → CloneTree) :
    let m := fun i => (c i).mass
    (L.fill c).mass=L.fold m ∧
    (L.fill c).num=(L.fill (fun i => tip (m i))).num+L.fold (fun i => (c i).num) ∧
    (L.fill c).den=(L.fill (fun i => tip (m i))).den+L.fold (fun i => (c i).den) := by
  dsimp only
  induction L with
  | hole i => simp [Layout.fill,Layout.fold,tip,num,den,h]
  | fork d g ih =>
    have massTip (i) : (tip (c i).mass).mass=(c i).mass := by simp [tip,mass]
    have hm (j) : ((g j).fill (fun i => tip (c i).mass)).mass =
        (g j).fold (fun i => (c i).mass) := by
      -- The mass identity needs no induction hypothesis about scores.
      have aux (q : Layout ι) : (q.fill (fun i => tip (c i).mass)).mass =
          q.fold (fun i => (c i).mass) := by
        induction q with
        | hole i => exact massTip i
        | fork d t hh => simp [Layout.fill,Layout.fold,mass,hh]
      exact aux _
    simp only [Layout.fill,Layout.fold,num,den,mass,zero_add,hm,fun j => (ih j).1,
      fun j => (ih j).2.1,fun j => (ih j).2.2,Finset.sum_add_distrib,add_assoc,and_self]

/-- A local pattern at an original vertex. The linear identity says that
each of its original child positions occurs exactly once among the holes. -/
structure Frame (n : ℕ) where
  arity : ℕ
  children : Fin arity → Layout (Fin n)
  uses : ∀ v : Fin n → ℝ, ∑ j, (children j).fold v = ∑ i, v i

def Frame.build (P : Frame n) (w : ℝ) (c : Fin n → CloneTree) :=
  CloneTree.node w P.arity (fun j => (P.children j).fill c)

def Frame.atom (P : Frame n) (m : Fin n → ℝ) := P.build 0 (fun i => tip (m i))

theorem Frame.parts (P : Frame n) (w : ℝ) (c : Fin n → CloneTree) :
    let m := fun i => (c i).mass
    (P.build w c).mass=w+∑ i,m i ∧
    (P.build w c).num=(P.atom m).num+∑ i,(c i).num ∧
    (P.build w c).den=(P.atom m).den+∑ i,(c i).den := by
  dsimp only
  have hC (j) := fill_parts (P.children j) c
  have hT (j) := (fill_parts (P.children j) (fun i => tip (c i).mass)).1
  have tipMass (x : ℝ) : (tip x).mass=x := by simp [tip,mass]
  simp only [tipMass] at hT
  simp only [Frame.atom,Frame.build,num,den,mass,fun j => (hC j).1,fun j => (hC j).2.1,
    fun j => (hC j).2.2,hT,P.uses,Finset.sum_add_distrib,add_assoc,and_self]

/-- An original-skeleton node chooses its pattern with the parameter at its
label. Giving every variable node a distinct label permits independent choices.
A singleton parameter fixes a hard node. -/
inductive Skeleton (I : Type) (P : I → Type) where
  | node (label : I) (weight : ℝ) (n : ℕ) (children : Fin n → Skeleton I P)
      (patterns : P label → Frame n)

variable {I : Type} {P : I → Type}

def Skeleton.original : Skeleton I P → CloneTree
  | .node _ w n c _ => .node w n (fun i => (c i).original)

def Skeleton.resolve (x : ∀ i, P i) : Skeleton I P → CloneTree
  | .node i w _ c frames => (frames (x i)).build w (fun j => (c j).resolve x)

theorem Skeleton.mass_invariant (s : Skeleton I P) (x : ∀ i, P i) :
    (s.resolve x).mass=s.original.mass := by
  induction s with
  | node i w n c f ih => simp [resolve,original,CloneTree.mass,Frame.parts,ih]

private def atLabel [DecidableEq I] {P : I → Type} {i : I} (f : P i → ℝ) (j : I) (q : P j) :=
  if h : j=i then f (h ▸ q) else 0

/-- Sum the actual local contributions at the requested parameter label.
For a uniquely labelled node this is exactly its own local contribution. -/
def Skeleton.contribution [DecidableEq I] (measure : CloneTree → ℝ) (j : I) (q : P j) :
    Skeleton I P → ℝ
  | .node _ _ _ c f =>
      atLabel (fun p => measure ((f p).atom (fun i => (c i).original.mass))) j q +
        ∑ i, (c i).contribution measure j q

private theorem contribution_node [Fintype I] [DecidableEq I] (measure : CloneTree → ℝ)
    (i : I) (w : ℝ) (n : ℕ) (c : Fin n → Skeleton I P) (f : P i → Frame n) (x : ∀ j, P j) :
    (∑ j, (Skeleton.node i w n c f).contribution measure j (x j)) =
      measure ((f (x i)).atom (fun k => (c k).original.mass)) +
        ∑ k, ∑ j, (c k).contribution measure j (x j) := by
  simp only [Skeleton.contribution,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun j k => (c k).contribution measure j (x j))]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [atLabel]
  · intro j _ hj; simp [atLabel,hj]
  · simp

/-- True numerator and weighted depth of the global substituted tree are sums
of the local values, including unary original nodes and positive internal weights. -/
theorem Skeleton.decomposition [Fintype I] [DecidableEq I] (s : Skeleton I P) (x : ∀ i, P i) :
    (s.resolve x).num=(∑ j, s.contribution num j (x j)) ∧
    (s.resolve x).den=(∑ j, s.contribution den j (x j)) := by
  induction s with
  | node i w n c f ih =>
    have H := (f (x i)).parts w (fun k => (c k).resolve x)
    rw [contribution_node,contribution_node]
    simpa only [Skeleton.resolve,fun k => (c k).mass_invariant x,fun k => (ih k).1,
      fun k => (ih k).2] using H.2

theorem Skeleton.local_extrema [Fintype I] [DecidableEq I] (s : Skeleton I P) (x : ∀ i, P i)
    (hd : ∀ y, 0<(s.resolve y).den) :
    let A := fun j p => s.contribution num j p
    let B := fun j p => s.contribution den j p
    let r := (s.resolve x).score
    ((∀ y, r≤(s.resolve y).score) ↔
      ∀ i p, LocalResolution.residual A B r i (x i) ≤ LocalResolution.residual A B r i p) ∧
    ((∀ y, (s.resolve y).score≤r) ↔
      ∀ i p, LocalResolution.residual A B r i p ≤ LocalResolution.residual A B r i (x i)) := by
  dsimp only
  let A := fun j p => s.contribution num j p
  let B := fun j p => s.contribution den j p
  have hs (y) : (s.resolve y).score=LocalResolution.totalScore A B y := by
    rw [score,(s.decomposition y).1,(s.decomposition y).2]; rfl
  have hB (y : ∀ i, P i) : 0 < ∑ j,B j (y j) := (s.decomposition y).2 ▸ hd y
  simp only [hs]
  exact ⟨LocalResolution.min_iff_local A B x hB,LocalResolution.max_iff_local A B x hB⟩

/-- Keep all original children directly under their original parent. -/
def unchanged (n : ℕ) : Frame n := ⟨n, Layout.hole, fun _ => rfl⟩

inductive Action
  | keep | pair01 | pair02 | pair12
  deriving DecidableEq

private def split (i j k : Fin 3) (hp : ∀ v : Fin 3 → ℝ, v i+v j+v k=∑ a,v a) : Frame 3 where
  arity := 2
  children := ![Layout.hole i, Layout.fork 2 ![Layout.hole j, Layout.hole k]]
  uses v := by simpa [Fin.sum_univ_two,Layout.fold,add_assoc] using hp v

def Action.frame : Action → Frame 3
  | .keep => unchanged 3
  | .pair01 => split 2 0 1 (fun v => by rw [Fin.sum_univ_three]; ring)
  | .pair02 => split 1 0 2 (fun v => by rw [Fin.sum_univ_three]; ring)
  | .pair12 => split 0 1 2 (fun v => by rw [Fin.sum_univ_three])

def U (m : Fin 3 → ℝ) := h (m 0+m 1+m 2)-h (m 0)-h (m 1)-h (m 2)
def C (m : Fin 3 → ℝ) := U m*(1/log 2-1/log 3)

def Action.extra (m : Fin 3 → ℝ) : Action → ℝ
  | .keep => 0
  | .pair01 => m 0+m 1
  | .pair02 => m 0+m 2
  | .pair12 => m 1+m 2

/-- Actual local numerator and denominator, with any of the three labelled pairings. -/
theorem Action.parts (m : Fin 3 → ℝ) (p : Action) :
    (p.frame.atom m).num = U m/(if p=.keep then log 3 else log 2) ∧
    (p.frame.atom m).den = m 0+m 1+m 2+p.extra m := by
  cases p <;> simp [Action.frame,unchanged,split,Frame.atom,Frame.build,Layout.fill,tip,num,den,mass,U,
    Action.extra,Fin.sum_univ_three,Fin.sum_univ_two,CloneTree.h,add_assoc,add_left_comm,add_comm] <;> ring

private theorem extra_pos {m : Fin 3 → ℝ} (hm : ∀ i, 0<m i) {p : Action} (hp : p≠.keep) : 0<p.extra m := by
  cases p with
  | keep => contradiction
  | pair01 => exact add_pos (hm 0) (hm 1)
  | pair02 => exact add_pos (hm 0) (hm 2)
  | pair12 => exact add_pos (hm 1) (hm 2)

def affine (r : ℝ) (m : Fin 3 → ℝ) (p : Action) := (p.frame.atom m).num-r*(p.frame.atom m).den

theorem gain (r : ℝ) (m : Fin 3 → ℝ) (p : Action) (hp : p≠.keep) :
    affine r m p-affine r m .keep=C m-r*p.extra m := by
  simp [affine,(Action.parts m p).1,(Action.parts m p).2,(Action.parts m .keep).1,
    (Action.parts m .keep).2,hp,C,Action.extra]; ring

/-- The three comparisons include the tie at the threshold. They apply at the global
endpoint parameter by Skeleton.local_extrema. -/
theorem threshold (r : ℝ) {m : Fin 3 → ℝ} (hm : ∀ i, 0<m i) {p : Action} (hp : p≠.keep) :
    (affine r m p < affine r m .keep ↔ C m/p.extra m < r) ∧
    (affine r m p = affine r m .keep ↔ C m/p.extra m = r) ∧
    (affine r m .keep < affine r m p ↔ r < C m/p.extra m) := by
  have H := gain r m p hp
  have e := extra_pos hm hp
  rw [div_lt_iff₀ e,div_eq_iff e.ne',lt_div_iff₀ e]
  exact ⟨by constructor <;> intro h <;> linarith,by constructor <;> intro h <;> linarith,
    by constructor <;> intro h <;> linarith⟩

theorem pair_order {r : ℝ} (hr : 0<r) (m : Fin 3 → ℝ) {p q : Action}
    (hp : p≠.keep) (hq : q≠.keep) :
    affine r m p ≤ affine r m q ↔ q.extra m ≤ p.extra m := by
  have a := gain r m p hp
  have b := gain r m q hq
  constructor
  · intro h
    apply (mul_le_mul_left hr).mp
    linarith
  · intro h
    linarith [mul_le_mul_of_nonneg_left h hr.le]

theorem gain_positive (m : Fin 3 → ℝ) (hm : ∀ j, 0<m j) : 0<C m := by
  let L : List WeightedBroom.Weight := [⟨m 0,hm 0⟩,⟨m 1,hm 1⟩,⟨m 2,hm 2⟩]
  have H := WeightedBroom.ent_pos (l:=L) (by simp [L])
  have hu : 0 < U m := by
    simp [L,WeightedBroom.ent,WeightedBroom.leavesH,WeightedBroom.mass] at H
    unfold U
    change 0 < WeightedBroom.h (m 0+m 1+m 2)-WeightedBroom.h (m 0)-WeightedBroom.h (m 1)-WeightedBroom.h (m 2)
    rw [add_assoc]
    linarith
  exact mul_pos hu (sub_pos.mpr (one_div_lt_one_div_of_lt (log_pos (by norm_num))
    (log_lt_log (by norm_num) (by norm_num))))

def rho : ℝ := 3/2*(log 3/log 2-1)

/-- All three binary pairings of three equal masses have the same increment.
The threshold slope is independent of the common child mass. -/
theorem equal_action (a : ℝ) (ha : 0<a) (p : Action) :
    let m : Fin 3 → ℝ := fun _ => a
    let d := if p=.keep then 0 else 2*a
    (p.frame.atom m).num-(Action.keep.frame.atom m).num=rho*d ∧
    (p.frame.atom m).den-(Action.keep.frame.atom m).den=d := by
  dsimp only
  have h2 : log (2:ℝ)≠0 := (log_pos (by norm_num)).ne'
  have h3 : log (3:ℝ)≠0 := (log_pos (by norm_num)).ne'
  have he : U (fun _ => a)=3*a*log 3 := by
    unfold U CloneTree.h
    rw [show a+a+a=3*a by ring,log_mul (by norm_num) ha.ne']; ring
  cases p <;> simp [Action.parts,Action.extra,rho,he,h3] <;> constructor <;> ring

/-- Every freely selectable site here is an equal-mass trifurcation.
The other sites may carry any fixed pattern, including forced resolutions. -/
def EqualSystem : Skeleton I (fun _ => Action) → Prop
  | .node _ _ n c f =>
    ((∀ p, f p=f .keep) ∨
      ∃ hn : n=3, ∃ a : ℝ, 0<a ∧ (∀ j, (c j).original.mass=a) ∧
        ∀ p, cast (congrArg Frame hn) (f p)=p.frame) ∧ ∀ j, EqualSystem (c j)

private theorem equal_local {n : ℕ} {c : Fin n → Skeleton I (fun _ => Action)} {f : Action → Frame n}
    (ok : (∀ p, f p=f .keep) ∨
      ∃ hn : n=3, ∃ a : ℝ, 0<a ∧ (∀ j, (c j).original.mass=a) ∧
        ∀ p, cast (congrArg Frame hn) (f p)=p.frame) (p : Action) :
    let base := fun q => (f q).atom (fun j => (c j).original.mass)
    let d := (base p).den-(base .keep).den
    (base p).num-(base .keep).num=rho*d ∧ 0≤d ∧ d≤(base .pair01).den-(base .keep).den := by
  dsimp only
  rcases ok with fixed | ⟨rfl,a,ha,hm,hf⟩
  · simp [fixed p,fixed .pair01]
  · have h : ∀ p, f p=p.frame := hf
    simp only [h,hm]
    have hp := equal_action a ha p
    have hF := (equal_action a ha .pair01).2
    dsimp only at hp hF
    rw [hp.2,hF,if_neg (by decide : Action.pair01≠.keep)]
    refine ⟨hp.1,?_⟩
    split <;> constructor <;> linarith

private theorem collect {n : ℕ} {a b c d e : Fin n → ℝ}
    (s : ∀ j, a j-b j=rho*(c j-d j) ∧ 0≤c j-d j ∧ c j-d j≤e j-d j) :
    (∑ j, a j)-(∑ j,b j)=rho*((∑ j,c j)-(∑ j,d j)) ∧
      0≤(∑ j,c j)-(∑ j,d j) ∧ (∑ j,c j)-(∑ j,d j)≤(∑ j,e j)-(∑ j,d j) := by
  simp only [←Finset.sum_sub_distrib,Finset.mul_sum]
  exact ⟨Finset.sum_congr rfl (fun i _ => (s i).1),Finset.sum_nonneg (fun i _ => (s i).2.1),
    Finset.sum_le_sum (fun i _ => (s i).2.2)⟩

theorem Skeleton.equal_increments (s : Skeleton I (fun _ => Action)) (ok : EqualSystem s)
    (x : I → Action) :
    let t := s.resolve x
    let b := s.resolve (fun _ => .keep)
    let f := s.resolve (fun _ => .pair01)
    t.num-b.num=rho*(t.den-b.den) ∧ 0≤t.den-b.den ∧ t.den-b.den≤f.den-b.den := by
  dsimp only
  induction s with
  | node i w n c f ih =>
    have ch := collect (fun j => ih j (ok.2 j))
    have loc := equal_local ok.1 (x i)
    have en (z : I → Action) := (Frame.parts (f (z i)) w (fun j => (c j).resolve z)).2
    simp only [Skeleton.mass_invariant] at en
    simp only [Skeleton.resolve,(en x).1,(en x).2,(en (fun _ => Action.keep)).1,
      (en (fun _ => Action.keep)).2,(en (fun _ => Action.pair01)).2]
    dsimp only at ch loc
    constructor
    · linear_combination loc.1+ch.1
    · constructor <;> linarith [ch.2.1,ch.2.2,loc.2.1,loc.2.2]

/-- The keep-all and split-all trees attain both ends. For equal mass a at a
soft vertex, T accumulates precisely 2a by equal_action and the decomposition. -/
theorem Skeleton.true_span (s : Skeleton I (fun _ => Action)) (ok : EqualSystem s)
    (hd : 0<(s.resolve (fun _ => .keep)).den) :
    let b := s.resolve (fun _ => .keep)
    let f := s.resolve (fun _ => .pair01)
    let T := f.den-b.den
    (∀ x, min b.score f.score ≤ (s.resolve x).score ∧ (s.resolve x).score≤max b.score f.score) ∧
      |f.score-b.score|=T/(b.den+T)*|rho-b.score| ∧
      (f.score=b.score ↔ T=0 ∨ rho=b.score) := by
  let b := s.resolve (fun _ => Action.keep)
  let f := s.resolve (fun _ => Action.pair01)
  let T := f.den-b.den
  have hj (x : I → Action) : (s.resolve x).score =
      LocalResolution.resolved b.num b.den rho ((s.resolve x).den-b.den) := by
    have inc := (s.equal_increments ok x).1
    change (s.resolve x).num-b.num=rho*((s.resolve x).den-b.den) at inc
    simp only [CloneTree.score,LocalResolution.resolved,add_sub_cancel]
    congr 1
    linarith
  have hb : b.score=LocalResolution.resolved b.num b.den rho 0 := by simp [LocalResolution.resolved,score]
  have hf : f.score=LocalResolution.resolved b.num b.den rho T := hj _
  have ht : 0≤T := (s.equal_increments ok (fun _ => .pair01)).2.1
  change (∀ x, min b.score f.score ≤ _ ∧ _ ≤ max b.score f.score) ∧
      |f.score-b.score|=T/(b.den+T)*|rho-b.score| ∧ (f.score=b.score ↔ T=0 ∨ rho=b.score)
  constructor
  · intro x
    rw [hb,hf,hj x]
    exact LocalResolution.resolved_between _ _ hd (s.equal_increments ok x).2.1 (s.equal_increments ok x).2.2
  · constructor
    · rw [hf,hb]
      simpa [LocalResolution.resolved,CloneTree.score] using LocalResolution.width b.num rho hd ht
    · rw [hf,hb]
      simpa [LocalResolution.resolved,CloneTree.score] using LocalResolution.equal_endpoints_iff b.num rho hd ht

/-- Complete lower and upper endpoint rules for a specified labelled pair.
The weak inequalities retain all ties, both between pairings and with keep. -/
theorem optimal_pair {m : Fin 3 → ℝ} (hm : ∀ i, 0<m i) {r : ℝ} (hr : 0<r)
    {p : Action} (hp : p≠.keep) :
    ((∀ q, affine r m p≤affine r m q) ↔
      (∀ q : Action, q≠.keep → q.extra m≤p.extra m) ∧ C m/p.extra m≤r) ∧
    ((∀ q, affine r m q≤affine r m p) ↔
      (∀ q : Action, q≠.keep → p.extra m≤q.extra m) ∧ r≤C m/p.extra m) := by
  have cutMin := not_congr (threshold r hm hp).2.2
  have cutMax := not_congr (threshold r hm hp).1
  simp only [not_lt] at cutMin cutMax
  constructor
  · constructor
    · intro win
      exact ⟨fun q hq => (pair_order hr m hp hq).mp (win q),cutMin.mp (win .keep)⟩
    · rintro ⟨h,cut⟩ q
      by_cases hq : q=.keep
      · subst q; exact cutMin.mpr cut
      · exact (pair_order hr m hp hq).mpr (h q hq)
  · constructor
    · intro win
      exact ⟨fun q hq => (pair_order hr m hq hp).mp (win q),cutMax.mp (win .keep)⟩
    · rintro ⟨h,cut⟩ q
      by_cases hq : q=.keep
      · subst q; exact cutMax.mpr cut
      · exact (pair_order hr m hq hp).mpr (h q hq)

/-- With the rest of the numerator and denominator held fixed, three pairings
have identical scores exactly when all child masses are equal. -/
theorem equal_pairings_iff (m : Fin 3 → ℝ) (hm : ∀ i, 0<m i) (A B : ℝ)
    (hN : 0<A+U m/log 2) (hB : 0≤B) :
    let J := fun p : Action => (A+(p.frame.atom m).num)/(B+(p.frame.atom m).den)
    (J .pair01=J .pair02 ∧ J .pair02=J .pair12) ↔ m 0=m 1 ∧ m 1=m 2 := by
  dsimp only
  simp only [Action.parts,Action.extra,reduceCtorEq,if_false]
  have h01 : 0<B+(m 0+m 1+m 2+(m 0+m 1)) := by linarith [hm 0,hm 1,hm 2]
  have h02 : 0<B+(m 0+m 1+m 2+(m 0+m 2)) := by linarith [hm 0,hm 1,hm 2]
  have h12 : 0<B+(m 0+m 1+m 2+(m 1+m 2)) := by linarith [hm 0,hm 1,hm 2]
  rw [div_eq_div_iff h01.ne' h02.ne',div_eq_div_iff h02.ne' h12.ne',
    mul_right_inj' hN.ne',mul_right_inj' hN.ne']
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

end ExtensionExtrema.Resolution
