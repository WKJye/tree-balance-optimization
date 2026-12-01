import ExtensionMatchingBridge

/-! E02, full binary version of the numerical three-dimensional matching
reduction. Markers above the old four-digit gadget occupy a fifth digit. -/
noncomputable section
open Classical
namespace Research.Matching.Binary
open ExtensionExtrema CloneTree Finset TaggedTree
open private Research.Matching.two_digits Research.Matching.gadget_mass
  Research.Matching.gadget_occupied Research.Matching.fork_perfect from ExtensionMatching
open private Research.Matching.evalBag Research.Matching.eval_one Research.Matching.source_digits
  Research.Matching.total_tags Research.Matching.inputTags_valid Research.Matching.encoded_positive
  Research.Matching.actual_mass Research.Matching.occupied_from_inventory
  Research.Matching.Admissible Research.Matching.scalar_inventory from ExtensionMatchingBridge

/-- An integer-weighted full binary tree, in both possible shapes. -/
inductive Tree
  | tip (w : ℕ)
  | branch (w : ℕ) (a b : Tree)

def Tree.actual : Tree → CloneTree
  | .tip w => leaf w
  | .branch w a b => fork w a.actual b.actual

def Tree.bag : Tree → Multiset ℕ
  | .tip w => {w}
  | .branch w a b => {w}+a.bag+b.bag

def Tree.count (f : ℕ → ℕ) : Tree → ℕ
  | .tip w => f w
  | .branch w a b => f w+a.count f+b.count f

private theorem tree_count (t : Tree) (f : ℕ → ℕ) : t.count f=Research.Matching.evalBag f t.bag := by
  induction t with
  | tip w => simp [Tree.count,Tree.bag,Research.Matching.eval_one]
  | branch w a b ha hb => simp only [Tree.count,Tree.bag,ha,hb,map_add,Research.Matching.eval_one]

private theorem real_bag (t : Tree) : inventory t.actual=t.bag.map (fun w : ℕ => (w:ℝ)) := by
  induction t with
  | tip w => simp [Tree.actual,Tree.bag,leaf,inventory]
  | branch w a b ha hb => simp [Tree.actual,Tree.bag,fork,inventory,Fin.sum_univ_two,ha,hb,add_assoc]

private theorem tree_mass (t : Tree) : t.actual.mass=(t.count id : ℕ) := by
  induction t with
  | tip w => simp [Tree.actual,leaf,mass,Tree.count]
  | branch w a b ha hb => simp [Tree.actual,fork,mass,Fin.sum_univ_two,Tree.count,ha,hb,add_assoc]

def fullBinary : CloneTree → Prop
  | .node _ n c => (n=0 ∨ n=2) ∧ ∀ i, fullBinary (c i)

private theorem binary_actual (t : Tree) : fullBinary t.actual := by
  induction t with
  | tip w => simp [Tree.actual,leaf,fullBinary]
  | branch w a b ha hb => simp [Tree.actual,fork,fullBinary,Fin.forall_fin_two,ha,hb]

private theorem lift_binary (t : CloneTree) (h : fullBinary t)
    (integer : ∀ w∈inventory t, ∃ n : ℕ, w=(n:ℝ)) : ∃ u : Tree, t=u.actual := by
  induction t with
  | node w n c ih =>
    obtain ⟨v,rfl⟩ := integer w (by simp [inventory])
    obtain ⟨d,hc⟩ := h
    rcases d with rfl | rfl
    · refine ⟨.tip v,?_⟩
      exact congrArg (CloneTree.node _ 0) (funext (fun i => i.elim0))
    · have C (i : Fin 2) := ih i (hc i) (fun w hw => integer w (Multiset.mem_add.mpr
        (.inr ((Finset.mem_sum _ _).mpr ⟨i,mem_univ i,hw⟩))))
      obtain ⟨a,ha⟩ := C 0
      obtain ⟨b,hb⟩ := C 1
      refine ⟨.branch v a b,congrArg (CloneTree.node _ 2) (funext ?_)⟩
      intro i; fin_cases i <;> assumption

private def mark (M w : ℕ) := if w=M then 1 else 0
private def low (M w : ℕ) := if w=M then 0 else w
private def massDigits (M : ℕ) (t : Tree) := t.count (low M)+M*t.count (mark M)

private theorem split_mass (M : ℕ) (t : Tree) : t.count id=massDigits M t := by
  induction t with
  | tip w => by_cases h : w=M <;> simp [massDigits,Tree.count,mark,low,h]
  | branch w a b ha hb =>
    unfold massDigits at *
    simp only [Tree.count,id_eq,mul_add]
    by_cases hw : w=M <;> simp [mark,low,hw] <;> omega

def blockMass (b K : ℕ) := encode b (4*K) 1 2 4

/-- Reading the top marker digit forces a complete binary scaffold, and recovers
a forest of precisely 2^k equal-mass, perfect true subtrees. -/
private theorem strip (M G k : ℕ) (hG : 0<G) (t : Tree) (hp : Perfect t.actual)
    (hm : t.count (mark M)=2^k-1) (hL : t.count (low M)=2^k*G)
    (cap : t.count (low M)<M) :
    ∃ L : List CloneTree, L.length=2^k ∧
      (∀ c∈L, Perfect c ∧ c.mass=(G:ℝ)) ∧
      inventory t.actual=Multiset.replicate (2^k-1) (M:ℝ)+(L.map inventory).sum := by
  induction k generalizing t with
  | zero =>
    have hh := split_mass M t
    simp [massDigits,hm,hL] at hh
    exact ⟨[t.actual],by simp,by simpa [tree_mass,hh] using hp,by simp⟩
  | succ k ih =>
    let H := 2^k
    have hH : 0<H := pow_pos (by decide) _
    have power : 2^(k+1)=H+H := by rw [pow_succ]; simp [H,two_mul,mul_two]
    rw [power] at hm hL ⊢
    cases t with
    | tip w =>
      change mark M w=_ at hm
      change low M w=_ at hL
      by_cases e : w=M
      · simp [low,e] at hL
        omega
      · simp [mark,e] at hm
        omega
    | branch w a b =>
      obtain ⟨ep,pa,pb⟩ := (Research.Matching.fork_perfect w a.actual b.actual).mp hp
      have ea := split_mass M a; have eb := split_mass M b
      simp only [tree_mass,Nat.cast_inj,ea,eb,massDigits] at ep
      change low M w+a.count (low M)+b.count (low M)<M at cap
      have es := Research.Matching.two_digits (by omega : a.count (low M)<M) (by omega : b.count (low M)<M) ep
      change mark M w+a.count (mark M)+b.count (mark M)=_ at hm
      change low M w+a.count (low M)+b.count (low M)=_ at hL
      have e : w=M := by
        by_contra e
        rw [show mark M w=0 by simp [mark,e]] at hm
        omega
      subst w
      simp [mark] at hm
      rw [show low M M=0 by simp [low],zero_add,add_mul] at hL
      have ac : a.count (mark M)=H-1 := by omega
      have al : a.count (low M)=H*G := by omega
      obtain ⟨A,lenA,perfA,invA⟩ := ih a pa ac al (by omega)
      obtain ⟨B,lenB,perfB,invB⟩ := ih b pb (es.2 ▸ ac) (es.1 ▸ al) (by omega)
      refine ⟨A++B,by simp [lenA,lenB,H],?_,?_⟩
      · intro c hc; exact (List.mem_append.mp hc).elim (perfA c) (perfB c)
      · have z : H+H-1=(H-1)+(H-1)+1 := by omega
        simp only [Tree.actual,fork,inventory,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
          invA,invB,List.map_append,List.sum_append,z,Multiset.replicate_add,
          Multiset.replicate_one,H]
        abel

private abbrev evalN (f : α → ℕ) := Research.Matching.evalBag f

def body {m : ℕ} (x y z : Fin m → ℕ) (K b : ℕ) :=
  (inputTags x y z).map (Tag.code K b)

def input {m : ℕ} (x y z : Fin m → ℕ) (K : ℕ) : Multiset ℕ :=
  let b := base m K
  Multiset.replicate (m-1) (b^4) + body x y z K b

private theorem sum_codes (K b : ℕ) (T : Multiset Tag) :
    (T.map (Tag.code K b)).sum=encode b (evalN (digit K 0) T) (evalN (digit K 1) T)
      (evalN (digit K 2) T) (evalN (digit K 3) T) := by
  induction T using Multiset.induction_on with
  | empty => simp [evalN,encode]
  | cons t T ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih]
    simp only [←Multiset.singleton_add,map_add,
      Research.Matching.eval_one,evalN,Tag.code,encode,mul_add]
    ring

private theorem body_sum {m K : ℕ} (x y z : Fin m → ℕ) (hx : ∀i,x i<K)
    (ht : ∑i,(x i+y i+z i)=m*K) (b : ℕ) :
    (body x y z K b).sum=m*blockMass b K := by
  obtain ⟨d0,d1,d2,d3⟩ := Research.Matching.source_digits x y z hx ht
  rw [body,sum_codes]
  simp only [evalN,d0,d1,d2,d3,blockMass,encode]
  ring

private theorem digit_cap {b x y e : ℕ} (hx : x<b) (hy : y<b^e) :
    x+b*y<b^(e+1) := by
  calc
    _ < b+b*y := Nat.add_lt_add_right hx _
    _ = b*(y+1) := by ring
    _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left b hy

private theorem body_cap (m K : ℕ) : m*blockMass (base m K) K < (base m K)^4 := by
  let b := base m K
  have z (a : ℕ) (h : a = 4*m*K ∨ a=m ∨ a=2*m ∨ a=4*m) : a<b := by dsimp [b,base]; omega
  have hh : 4*m < b^1 := by simpa using z _ (by simp)
  have e := digit_cap (z (4*m*K) (by simp)) (digit_cap (z m (by simp)) (digit_cap (z (2*m) (by simp)) hh))
  change m*blockMass b K < b^4
  convert e using 1
  unfold blockMass encode
  ring

private theorem counts_from_bag {M : ℕ} {B : Multiset ℕ} {v : ℕ} (hc : B.sum<M) (t : Tree)
    (he : t.bag=Multiset.replicate v M+B) :
    t.count (mark M)=v ∧ t.count (low M)=B.sum := by
  have small (w : ℕ) (hw : w∈B) : w<M := by
    obtain ⟨r,eq⟩ := Multiset.exists_cons_of_mem hw
    rw [eq,Multiset.sum_cons] at hc; omega
  have gm : B.map (mark M)=B.map (fun _ => 0) :=
    Multiset.map_congr rfl (fun w hw => by simp [mark,(small w hw).ne])
  have gl : B.map (low M)=B.map id :=
    Multiset.map_congr rfl (fun w hw => by simp [low,(small w hw).ne])
  simp only [tree_count,he,map_add,Research.Matching.evalBag,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    Multiset.map_replicate,gm,gl]
  simp [mark,low]

private theorem node_integer {t : CloneTree} {s : Multiset ℕ} (hi : inventory t=s.map (fun a : ℕ => (a:ℝ)))
    (hb : fullBinary t) : ∃ a : Tree, a.actual=t ∧ a.bag=s := by
  have h (t : CloneTree) (hb : fullBinary t) (hc : ∀ w∈inventory t, ∃ u : ℕ, (u:ℝ)=w) :
      ∃ a : Tree, a.actual=t := by
    obtain ⟨a,ha⟩ := lift_binary t hb (fun w h => by simpa [eq_comm] using hc w h)
    exact ⟨a,ha.symm⟩
  obtain ⟨a,ha⟩ := h t hb (fun w hw => by
    rw [hi,Multiset.mem_map] at hw
    obtain ⟨u,_,rfl⟩ := hw
    exact ⟨u,rfl⟩)
  refine ⟨a,ha,Multiset.map_injective (Nat.cast_injective (R:=ℝ)) ?_⟩
  rw [←real_bag,ha,hi]

private theorem decode_blocks {m k K : ℕ} (hlen : m=2^k) (hm : 2≤m) (x y z : Fin m → ℕ)
    (hx : ∀i,x i<K) (hy : ∀i,y i<K) (hz : ∀i,z i<K) (ht : ∑i,(x i+y i+z i)=m*K)
    (L : List CloneTree) (len : L.length=m)
    (hi : (L.map inventory).sum=((inputTags x y z).map (fun t => (t.code K (base m K):ℝ))))
    (hp : ∀ c ∈ L, Perfect c ∧ c.mass=(blockMass (base m K) K : ℕ)) : Solvable x y z K := by
  let b := base m K
  have hb : 4*K+4 < b := by dsimp [b,base]; nlinarith
  have valid := Research.Matching.inputTags_valid hx hy hz
  let c := L.get
  have sumC : ∑i, inventory (c i) = (L.map inventory).sum := by
    rw [←Fin.sum_ofFn]; change (List.ofFn (inventory ∘ L.get)).sum=_
    rw [←List.map_ofFn]; simp
  obtain ⟨g,real,inv⟩ := lift_forest hb c _ valid (sumC.trans hi)
  obtain ⟨h0,h1,h2,h3⟩ := Research.Matching.source_digits x y z hx ht
  have bound (j : Fin 4) : ∑ i,(g i).total (digit K j) < b := by
    simp only [Research.Matching.total_tags,←map_sum,inv]
    fin_cases j
    · exact h0.trans_lt (by dsimp [b,base]; omega)
    · exact h1.trans_lt (by dsimp [b,base]; omega)
    · exact h2.trans_lt (by dsimp [b,base]; omega)
    · exact h3.trans_lt (by dsimp [b,base]; omega)
  have small (i) (j) := (single_le_sum (fun l _ => Nat.zero_le ((g l).total (digit K j))) (mem_univ i)).trans_lt (bound j)
  apply recover_forest g x y z inv
  intro i
  have ray := hp _ (List.get_mem L i)
  have br := split_of_perfect (by rw [real]; exact ray.1) (small i)
  have mg : (c i).mass=(blockMass b K : ℕ) := ray.2
  rw [←real i,realized_mass,Nat.cast_inj] at mg
  have eq := (compare_coordinates (small i 0) (small i 1) (small i 2)
    (show 4*K<b by omega) (show 1<b by omega) (show 2<b by omega)).mp mg
  cases E : g i with
  | node tag d ch =>
    rw [E] at br eq
    apply classify_branch br _ eq.1 eq.2.1 eq.2.2.1 eq.2.2.2
    intro a ha
    apply valid (.X a)
    rw [←inv]
    apply (Finset.mem_sum _ _).mpr
    exact ⟨i,mem_univ _,by rw [E,TaggedTree.tags,ha]; simp⟩

/-- A fixed unlabelled family of full binary shapes. Leaf weights are free;
the terminal five-vertex gadget attaches one leaf and one fork of two leaves. -/
inductive Shape : ℕ → CloneTree → Prop
  | bottom (w p y l r : ℕ) : Shape 0 (fork w (leaf p) (fork y (leaf l) (leaf r)))
  | branch {k : ℕ} {a b : CloneTree} (w : ℕ) (ha : Shape k a) (hb : Shape k b) :
      Shape (k+1) (fork w a b)

private theorem Shape.full {k : ℕ} {t : CloneTree} (p : Shape k t) : fullBinary t := by
  induction p with
  | bottom => simp [fork,leaf,fullBinary,Fin.forall_fin_two]
  | branch w _ _ ia ib => simp [fork,fullBinary,Fin.forall_fin_two,ia,ib]

private theorem pack {G M : ℕ} (k : ℕ) (L : List CloneTree) (hlen : L.length=2^k)
    (hh : ∀ c∈L, Perfect c ∧ Shape 0 c ∧ c.mass=(G:ℝ)) :
    ∃ t : CloneTree, Shape k t ∧ Perfect t ∧
      t.mass=(2^k:ℕ)*G+((2^k-1:ℕ):ℝ)*M ∧
      inventory t=Multiset.replicate (2^k-1) (M:ℝ)+(L.map inventory).sum := by
  induction k generalizing L with
  | zero =>
    obtain ⟨t,rfl⟩ := List.length_eq_one_iff.mp (by simpa using hlen)
    have h := hh t (by simp)
    exact ⟨t,h.2.1,h.1,by simp [h.2.2],by simp⟩
  | succ k ih =>
    let H := 2^k
    have hpos : 0<H := pow_pos (by decide) _
    have he : 2^(k+1)=H+H := by rw [pow_succ,mul_two]
    rw [he] at hlen ⊢
    let A := L.take H
    let B := L.drop H
    have split : A++B=L := List.take_append_drop ..
    have hA : A.length=H := by simp [A,hlen]
    have hB : B.length=H := by simp [B,hlen]
    obtain ⟨a,pa,ba,ma,ia⟩ := ih A hA (fun c h => hh c (split ▸ List.mem_append_left B h))
    obtain ⟨b,pb,bb,mb,ib⟩ := ih B hB (fun c h => hh c (split ▸ List.mem_append_right A h))
    have minus : H+H-1=(H-1)+(H-1)+1 := by omega
    refine ⟨fork M a b,.branch M pa pb,(Research.Matching.fork_perfect ..).mpr ⟨ma.trans mb.symm,ba,bb⟩,?_,?_⟩
    · simp only [fork,mass,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,ma,mb,minus,Nat.cast_add,
        Nat.cast_one,H]; ring
    · rw [←split,minus]
      simp only [fork,inventory,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,ia,ib,
        Multiset.replicate_add,Multiset.replicate_one,List.map_append,List.sum_append,H]
      abel

private theorem input_positive {m K : ℕ} (hm : 2≤m) (x y z : Fin m → ℕ) :
    ∀ u∈input x y z K, 0<u := by
  let b := base m K
  have hb : 0<b := by dsimp [b,base]; omega
  intro u hx
  rcases Multiset.mem_add.mp hx with hu | hu
  · rw [Multiset.eq_of_mem_replicate hu]
    exact pow_pos hb _
  · obtain ⟨s,_,rfl⟩ := Multiset.mem_map.mp hu
    exact Research.Matching.encoded_positive hb s

/-- Any scalar realization of the fixed inventory has a valid occupied tree. -/
private theorem occupied_input {m K : ℕ} (hm : 2≤m) (x y z : Fin m → ℕ) {t : CloneTree}
    (hi : inventory t=(input x y z K).map (fun v : ℕ => (v:ℝ))) : occupied t := by
  apply Research.Matching.occupied_from_inventory
  intro v hv
  rw [hi] at hv
  obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hv
  exact_mod_cast input_positive hm x y z u hu

private theorem completeness {m k K : ℕ} (hm : 2≤m) (size : m=2^k) (x y z : Fin m → ℕ)
    (hx : ∀i,x i<K) (hy : ∀i,y i<K) (hz : ∀i,z i<K) (ht : ∑i,(x i+y i+z i)=m*K)
    {t : CloneTree} (full : fullBinary t) (score1 : t.score=1)
    (hi : inventory t=(input x y z K).map (fun v : ℕ => (v:ℝ))) : Solvable x y z K := by
  let b := base m K
  let M := b^4
  let G := blockMass b K
  have hg : 0<G := by dsimp [G,blockMass,encode,b,base]; positivity
  have bound : (body x y z K b).sum<M := (body_sum x y z hx ht b).trans_lt (body_cap m K)
  have occ := occupied_input hm x y z hi
  have perf : Perfect t := by
    cases t with
    | node w n ch =>
      have nn : 0<n := by by_contra! hh; obtain rfl := Nat.eq_zero_of_le_zero hh; simp [score,den] at score1
      exact (full_score_iff nn occ).mp score1
  obtain ⟨a,ha,bag⟩ := node_integer hi full
  obtain ⟨markEq,lowEq⟩ := counts_from_bag bound a bag
  change a.count (mark M)=m-1 at markEq
  change a.count (low M)=(body x y z K b).sum at lowEq
  obtain ⟨L,len,ph,inv⟩ := strip M G k hg a (ha ▸ perf) (size ▸ markEq)
    (size ▸ lowEq.trans (body_sum x y z hx ht b)) (lowEq.trans_lt bound)
  apply decode_blocks size hm x y z hx hy hz ht L (len.trans size.symm) _ ph
  rw [ha,hi,input,Multiset.map_add,Multiset.map_replicate,←size] at inv
  have rwInv : (L.map inventory).sum=((body x y z K b).map (fun v : ℕ => (v:ℝ))) :=
    (add_left_cancel inv).symm
  simpa only [body,Multiset.map_map,Function.comp_def] using rwInv

private theorem soundness {m k K : ℕ} (hm : 2≤m) (size : m=2^k) (x y z : Fin m → ℕ)
    (hx : ∀i,x i<K) (sol : Solvable x y z K) :
    ∃ t : CloneTree, Shape k t ∧ inventory t=(input x y z K).map (fun v : ℕ => (v:ℝ)) ∧ t.score=1 := by
  let b := base m K
  obtain ⟨σ,τ,valid⟩ := sol
  let g (i : Fin m) := gadget b K (x i) (y (σ i)) (z (τ i))
  let L := List.ofFn g
  have hp : ∀ c∈L, Perfect c ∧ Shape 0 c ∧ c.mass=(blockMass b K : ℕ) := by
    intro c hc
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    refine ⟨(gadget_perfect_iff (hx i).le).mpr (valid i),.bottom ..,?_⟩
    rw [show (g i).mass=(b+2*b^2+4*b^3+4*K : ℕ) by
      exact_mod_cast Research.Matching.gadget_mass (b:=b) (valid i)]
    norm_cast
    unfold blockMass encode
    ring
  obtain ⟨t,shape,perf,_,inv⟩ := pack (M:=b^4) k L (by simp [L,size]) hp
  have baseInv := (assigned_inventory x y z K σ τ).trans (Research.Matching.scalar_inventory x y z K)
  have bodyInv : (L.map inventory).sum=(body x y z K b).map (fun v : ℕ => (v:ℝ)) := by
    simp only [body,Multiset.map_map,Function.comp_def,L,List.map_ofFn,Fin.sum_ofFn]
    apply add_left_cancel (a:={((rootWeight b K x y z:ℕ):ℝ)})
    exact baseInv
  have hi : inventory t=(input x y z K).map (fun v : ℕ => (v:ℝ)) := by
    simp only [inv,input,Multiset.map_add,Multiset.map_replicate,bodyInv,←size,b]
  refine ⟨t,shape,hi,?_⟩
  have occ := occupied_input hm x y z hi
  have rootInternal : ∀ {j : ℕ} {t : CloneTree}, Shape j t → match t with | .node _ n _ => 0<n := by
    rintro _ _ h
    cases h <;> change 0<2 <;> decide
  have ri := rootInternal shape
  cases t with
  | node w n c => exact (full_score_iff ri occ).mpr perf

/-- Binary and fixed-shape reductions, including all weight multiplicities.
The input consists only of scalar weights; the fixed shape depends only on m. -/
theorem power_two_reduction {m k K : ℕ} (hm : 2≤m) (size : m=2^k) (x y z : Fin m → ℕ)
    (hx : ∀i,x i<K) (hy : ∀i,y i<K) (hz : ∀i,z i<K) (ht : ∑i,(x i+y i+z i)=m*K) :
    let inv := (input x y z K).map (fun v : ℕ => (v:ℝ))
    ((∃ t : CloneTree, fullBinary t ∧ inventory t=inv ∧ t.score=1) ↔ Solvable x y z K) ∧
      ((∃ t : CloneTree, Shape k t ∧ inventory t=inv ∧ t.score=1) ↔ Solvable x y z K) := by
  dsimp only
  have rev {t : CloneTree} H E S := completeness hm size x y z hx hy hz ht (t:=t) H S E
  exact ⟨⟨fun ⟨_,h,e,f⟩ => rev h e f, fun v => by
      obtain ⟨t,h,e,f⟩ := soundness hm size x y z hx v; exact ⟨t,h.full,e,f⟩⟩,
    ⟨fun ⟨_,h,e,f⟩ => rev h.full e f,soundness hm size x y z hx⟩⟩

/-- Height measured in edges to actual leaves. Both possible depths occur. -/
def leafDepth : ℕ → CloneTree → Prop
  | 0, .node _ n _ => n=0
  | d+1, .node _ _ c => ∃ i, leafDepth d (c i)

theorem Shape.leaf_depths {k : ℕ} {t : CloneTree} (sh : Shape k t) (d : ℕ) :
    leafDepth d t ↔ d=k+1 ∨ d=k+2 := by
  induction sh generalizing d with
  | bottom =>
    rcases d with _|d
    · simp [leafDepth,fork]
    rcases d with _|d
    · simp [leafDepth,fork,leaf,Fin.exists_fin_two]
    rcases d with _|d
    · simp [leafDepth,fork,leaf,Fin.exists_fin_two]
    · simp [leafDepth,fork,leaf,Fin.exists_fin_two]
  | branch w a b ia ib =>
    cases d with
    | zero => simp [leafDepth,fork]
    | succ d => simp [leafDepth,fork,Fin.exists_fin_two,ia,ib]

private theorem cover (n : ℕ) (hn : 0<n) : ∃ k, 2≤2^k ∧ n≤2^k ∧ 2^k≤2*n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n≤2
    · exact ⟨1,by decide,by simpa using small,by simp; omega⟩
    obtain ⟨k,lb,lo,hi⟩ := ih (n-1) (by omega) (by omega)
    by_cases bound : n≤2^k
    · exact ⟨k,lb,bound,by omega⟩
    · refine ⟨k+1,?_,?_,?_⟩ <;> rw [pow_succ] <;> omega

/-- The checked output from arbitrary positive lists; illegal numerical
promises map to the fixed two-node NO instance. -/
def checkedInput {n : ℕ} (d B : ℕ) (x y z : Fin n → ℕ) : Multiset ℝ :=
  if Research.Matching.Admissible x y z B then
    (input (reindexedPad (d:=d) x 1) (reindexedPad y 2) (reindexedPad z (10*B-3)) (10*B)).map
      (fun v : ℕ => (v:ℝ))
  else {1}+{1}

open private Research.Matching.solvable_reindex Research.Matching.admissible_of_solution
  Research.Matching.two_weights_no from ExtensionMatchingBridge

theorem all_positive_binary_reduction {n B : ℕ} (hn : 0<n) (hB : 0<B) (x y z : Fin n → ℕ)
    (hx : ∀i,0<x i) (hy : ∀i,0<y i) (hz : ∀i,0<z i) :
    ∃ d k, n+d=2^k ∧ n+d≤2*n ∧
      ((∃ t : CloneTree, fullBinary t ∧ inventory t=checkedInput d B x y z ∧ t.score=1) ↔ Solvable x y z B) ∧
      ((∃ t : CloneTree, Shape k t ∧ inventory t=checkedInput d B x y z ∧ t.score=1) ↔ Solvable x y z B) := by
  obtain ⟨k,h2,lo,hi⟩ := cover n hn
  let d := 2^k-n
  have hd : n+d=2^k := by dsimp [d]; omega
  refine ⟨d,k,hd,hd.trans_le hi,?_⟩
  by_cases good : Research.Matching.Admissible x y z B
  · let X := reindexedPad (d:=d) x 1
    let Y := reindexedPad (d:=d) y 2
    let Z := reindexedPad (d:=d) z (10*B-3)
    have bound (a : Fin n → ℕ) (h : ∀i,a i<B) (w : ℕ) (hw : w<10*B) (i : Fin (n+d)) :
        reindexedPad a w i < 10*B := by
      unfold reindexedPad Function.comp
      cases finSumFinEquiv.symm i with
      | inl j => simp [padded]; have := h j; omega
      | inr j => exact hw
    have total : ∑ i,(X i+Y i+Z i)=(n+d)*(10*B) := by
      let f (j : Fin n ⊕ Fin d) := padded x 1 j+padded y 2 j+padded z (10*B-3) j
      change ∑ i,f (finSumFinEquiv.symm i)=_
      rw [Equiv.sum_comp,Fintype.sum_sum_type]
      have left (i : Fin n) : f (.inl i)=10*(x i+y i+z i) := by simp [f,padded]; ring
      have right (i : Fin d) : f (.inr i)=10*B := by simp [f,padded]; omega
      simp only [left,right,←mul_sum,good.2.2.2,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
      ring
    have src : Solvable X Y Z (10*B) ↔ Solvable x y z B :=
      (Research.Matching.solvable_reindex (@finSumFinEquiv n d) _ _ _ _).trans (padding_iff hB x y z)
    have eq := power_two_reduction (show 2≤n+d by omega) hd X Y Z (bound x good.1 1 (by omega))
      (bound y good.2.1 2 (by omega)) (bound z good.2.2.1 (10*B-3) (by omega)) total
    simpa only [checkedInput,if_pos good,X,Y,Z] using And.intro (eq.1.trans src) (eq.2.trans src)
  · have no := mt (Research.Matching.admissible_of_solution hx hy hz) good
    simp only [checkedInput,if_neg good,iff_false_intro no,iff_false]
    exact ⟨fun ⟨t,_,hi,sc⟩ => Research.Matching.two_weights_no t hi sc,
      fun ⟨t,_,hi,sc⟩ => Research.Matching.two_weights_no t hi sc⟩

/-- The reduction outputs 6m-1 scalar integers. Every one is at most the
fourth power of the explicit polynomial base 1+4mK+4m. -/
theorem size_bound {m K : ℕ} (hm : 2≤m) (x y z : Fin m → ℕ) (hx : ∀i,x i<K)
    (ht : ∑i,(x i+y i+z i)=m*K) :
    (input x y z K).card=6*m-1 ∧
      ∀ v∈input x y z K, 0<v ∧ v≤(base m K)^4 := by
  let b := base m K
  have bound := (body_sum x y z hx ht b).trans_lt (body_cap m K)
  constructor
  · simp [input,body,inputTags,Multiset.card_sum]; omega
  · intro v hv
    refine ⟨input_positive hm x y z v hv,?_⟩
    rcases Multiset.mem_add.mp hv with h | h
    · rw [Multiset.eq_of_mem_replicate h]
    · obtain ⟨l,e⟩ := Multiset.exists_cons_of_mem h
      change body x y z K b = _ at e
      rw [e,Multiset.sum_cons] at bound
      exact (Nat.le_add_right v _).trans bound.le

end Research.Matching.Binary
