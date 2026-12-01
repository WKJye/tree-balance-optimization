import ExtensionTriplets

/-! E03. Insert successively missing distinct labels into a fixed binary
skeleton. Larger labels are inserted later; this leaves the existing
least-label orientation unchanged. The edge above the root is allowed. -/
namespace RootedTriplets.Placement
open Finset
variable {α : Type*} [LinearOrder α]

def join : Option (Tree α) → Option (Tree α) → Option (Tree α)
  | none,r => r
  | l,none => l
  | some l,some r => some (.fork l r)

def eraseLeaf (z : α) : Tree α → Option (Tree α)
  | .leaf x => if x=z then none else some (.leaf x)
  | .fork l r => join (eraseLeaf z l) (eraseLeaf z r)

def insertLeaf (z : α) : Tree α → Finset (Tree α)
  | .leaf x => {.fork (.leaf x) (.leaf z)}
  | .fork l r => insert (.fork (.fork l r) (.leaf z))
      (((insertLeaf z l).image (fun v => Tree.fork v r)) ∪
       ((insertLeaf z r).image (fun v => Tree.fork l v)))

def vertices : Tree α → ℕ
  | .leaf _ => 1
  | .fork l r => 1+vertices l+vertices r

def sorted : Tree α → Prop
  | .leaf _ => True
  | .fork l r => leastLabel l<leastLabel r ∧ sorted l ∧ sorted r

private theorem least_mem (t : Tree α) : leastLabel t∈labels t := min'_mem _ _
private theorem least_le (t : Tree α) {v : α} (hv : v∈labels t) : leastLabel t≤v := min'_le _ _ hv

theorem sorted_orient (t : Tree α) (hs : sorted t) : orient t=t := by
  induction t with
  | leaf _ => rfl
  | fork l r il ir => simp [orient,hs.1,il hs.2.1,ir hs.2.2]

theorem erase_absent (z : α) (t : Tree α) (h : z∉labels t) : eraseLeaf z t=some t := by
  induction t with
  | leaf v => have hn : v≠z := fun e => h (by simp [labels,e]);simp [eraseLeaf,hn]
  | fork l r il ir =>
    obtain ⟨hl,hr⟩ := not_or.mp (show ¬(z∈labels l ∨ z∈labels r) by simpa [labels] using h)
    simp [eraseLeaf,il hl,ir hr,join]

private theorem branch_cases {z : α} {l r u : Tree α} :
    u∈insertLeaf z (.fork l r) ↔ u=.fork (.fork l r) (.leaf z) ∨
      (∃v∈insertLeaf z l,u=.fork v r) ∨ (∃v∈insertLeaf z r,u=.fork l v) := by
  simp [insertLeaf,eq_comm]

theorem inserted_labels (z : α) (t u : Tree α) (h : u∈insertLeaf z t) :
    labels u=insert z (labels t) := by
  induction t generalizing u with
  | leaf x => obtain rfl := mem_singleton.mp h;ext i;simp [labels,or_comm]
  | fork l r il ir =>
    rcases branch_cases.mp h with rfl|⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
    · ext i;simp [labels,or_comm,or_left_comm]
    · rw [labels,il _ hv,labels,insert_union]
    · rw [labels,ir _ hv,labels,union_insert]

theorem root_insert (z : α) (t : Tree α) : Tree.fork t (.leaf z)∈insertLeaf z t := by
  cases t <;> simp [insertLeaf]

theorem inserted_vertices (z : α) (t u : Tree α) (h : u∈insertLeaf z t) :
    vertices u=vertices t+2 := by
  induction t generalizing u with
  | leaf x => obtain rfl := mem_singleton.mp h;rfl
  | fork l r il ir =>
    rcases branch_cases.mp h with rfl|⟨v,hv,rfl⟩|⟨v,hv,rfl⟩ <;> simp only [vertices]
    · omega
    · rw [il _ hv];omega
    · rw [ir _ hv];omega

theorem undo_insert (z : α) (t u : Tree α) (fresh : z∉labels t) (h : u∈insertLeaf z t) :
    eraseLeaf z u=some t := by
  induction t generalizing u with
  | leaf x =>
    obtain rfl := mem_singleton.mp h
    simp [eraseLeaf,show x≠z by rintro rfl;exact fresh (by simp [labels]),join]
  | fork l r il ir =>
    have hl : z∉labels l := fun hh => fresh (mem_union_left _ hh)
    have hr : z∉labels r := fun hh => fresh (mem_union_right _ hh)
    rcases branch_cases.mp h with rfl|⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
    · simp only [eraseLeaf,↓reduceIte,erase_absent _ _ hl,erase_absent _ _ hr,join]
    · simp [eraseLeaf,il v hl hv,erase_absent _ _ hr,join]
    · simp [eraseLeaf,ir v hr hv,erase_absent _ _ hl,join]

private theorem not_new_leaf {z : α} {t : Tree α} : Tree.leaf z∉insertLeaf z t := by
  cases t with
  | leaf x => simp [insertLeaf]
  | fork l r => simp [branch_cases]

/-- The three disjoint insertion families also permit sums with repeated
numeric outcomes. Those repetitions must count toward tied endpoint counts. -/
theorem insertion_sum {M : Type*} [AddCommMonoid M] (z : α) (l r : Tree α)
    (fresh : z∉labels (.fork l r)) (f : Tree α→M) :
    ∑u∈insertLeaf z (.fork l r),f u = f (.fork (.fork l r) (.leaf z))+
      ((∑u∈insertLeaf z l,f (.fork u r))+(∑u∈insertLeaf z r,f (.fork l u))) := by
  have hl : z∉labels l := fun hh => fresh (mem_union_left _ hh)
  have hr : z∉labels r := fun hh => fresh (mem_union_right _ hh)
  let L := (insertLeaf z l).image (fun v => Tree.fork v r)
  let R := (insertLeaf z r).image (fun v => Tree.fork l v)
  have H : Disjoint L R := by
    apply disjoint_left.mpr
    rintro _ hL hR
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hL
    obtain ⟨v,_,eq⟩ := mem_image.mp hR
    have e := (Tree.fork.inj eq).1
    subst u
    exact hl ((inserted_labels z l l hu).symm ▸ mem_insert_self _ _)
  have newroot : Tree.fork (.fork l r) (.leaf z) ∉ L∪R := by
    intro hh
    rcases mem_union.mp hh with h|h
    · obtain ⟨v,_,e⟩ := mem_image.mp h
      have eq := (Tree.fork.inj e).2
      exact hr (by rw [eq];simp [labels])
    · obtain ⟨v,hv,e⟩ := mem_image.mp h
      exact not_new_leaf ((Tree.fork.inj e).2 ▸ hv)
  change (∑u∈insert _ (L∪R),f u)=_
  rw [sum_insert newroot,sum_union H]
  dsimp only [L,R]
  rw [sum_image (fun _ _ _ _ h => (Tree.fork.inj h).1),sum_image (fun _ _ _ _ h => (Tree.fork.inj h).2)]

theorem insert_count (z : α) (t : Tree α) (fresh : z∉labels t) : (insertLeaf z t).card=vertices t := by
  induction t with
  | leaf x => simp [insertLeaf,vertices]
  | fork l r il ir =>
    have h := insertion_sum z l r fresh (fun _ => (1:ℕ))
    have hl : z∉labels l := fun hh => fresh (mem_union_left _ hh)
    have hr : z∉labels r := fun hh => fresh (mem_union_right _ hh)
    simpa [il hl,ir hr,vertices,Nat.add_assoc] using h

private theorem insert_least {z : α} {t u : Tree α} (hu : u∈insertLeaf z t)
    (hm : ∀ i∈labels t,i<z) : leastLabel u=leastLabel t := by
  have eq := inserted_labels _ _ _ hu
  refine le_antisymm (least_le _ (eq ▸ mem_insert_of_mem (least_mem t))) ?_
  have h := least_mem u
  rw [eq,mem_insert] at h
  rcases h with h|h
  · rw [h];exact (hm _ (least_mem t)).le
  · exact least_le _ h

private theorem least_leaf (z : α) : leastLabel (.leaf z)=z := by simp [leastLabel,labels]

theorem insert_flags {z : α} (t u : Tree α) (h : u∈insertLeaf z t)
    (hm : ∀ i∈labels t,i<z) : (distinct u ↔ distinct t) ∧ (sorted u ↔ sorted t) := by
  have fresh : z∉labels t := fun hh => (lt_irrefl z) (hm z hh)
  have root (a : Tree α) (hmax : ∀i∈labels a,i<z) :
      (distinct (.fork a (.leaf z)) ↔ distinct a) ∧ (sorted (.fork a (.leaf z)) ↔ sorted a) := by
    have hz : z∉labels a := fun hh => (lt_irrefl z) (hmax z hh)
    simp [distinct,sorted,labels,least_leaf,hz,hmax _ (least_mem a)]
  induction t generalizing u with
  | leaf x => obtain rfl := mem_singleton.mp h;exact root _ hm
  | fork l r il ir =>
    have mL := fun i (hi : i∈labels l) => hm i (mem_union_left _ hi)
    have mR := fun i (hi : i∈labels r) => hm i (mem_union_right _ hi)
    have fL : z∉labels l := fun h => fresh (mem_union_left _ h)
    have fR : z∉labels r := fun h => fresh (mem_union_right _ h)
    rcases branch_cases.mp h with rfl|⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
    · exact root _ hm
    · have I := il v hv mL fL
      simp [distinct,sorted,inserted_labels _ _ _ hv,insert_least hv mL,I.1,I.2,fR]
    · have I := ir v hv mR fR
      simp [distinct,sorted,inserted_labels _ _ _ hv,insert_least hv mR,I.1,I.2,fL]

private theorem none_leaf (z : α) (t : Tree α) (hd : distinct t) (h : eraseLeaf z t=none) : t=.leaf z := by
  induction t with
  | leaf x => by_cases eq : x=z <;> simp_all [eraseLeaf]
  | fork l r il ir =>
    have hl : eraseLeaf z l=none := by
      cases a : eraseLeaf z l <;> cases b : eraseLeaf z r <;> simp_all [eraseLeaf,join]
    have hr : eraseLeaf z r=none := by
      cases a : eraseLeaf z l <;> cases b : eraseLeaf z r <;> simp_all [eraseLeaf,join]
    obtain ⟨dis,dl,dr⟩ := hd
    rw [il dl hl,ir dr hr] at dis
    simp [labels] at dis

/-- Reverse deletion on any distinct, canonically oriented tree. If the
largest label is present and deleting it leaves a tree, it was inserted
above precisely one old node, including possibly the root. -/
theorem recover_insertion (z : α) (u t : Tree α) (du : distinct u) (so : sorted u)
    (hz : z∈labels u) (hm : ∀i∈labels u,i≤z) (he : eraseLeaf z u=some t) :
    u∈insertLeaf z t := by
  induction u generalizing t with
  | leaf x =>
    obtain rfl : z=x := mem_singleton.mp hz
    simp [eraseLeaf] at he
  | fork l r il ir =>
    obtain ⟨dis,dl,dr⟩ := du
    obtain ⟨comp,sl,sr⟩ := so
    rcases mem_union.mp hz with zl|zr
    · have nr : z∉labels r := fun hh => disjoint_left.mp dis zl hh
      rw [eraseLeaf,erase_absent z r nr] at he
      cases e : eraseLeaf z l with
      | none =>
        obtain rfl := none_leaf z l dl e
        rw [least_leaf] at comp
        exact ((not_lt_of_ge (hm _ (mem_union_right _ (least_mem r)))) comp).elim
      | some v =>
        rw [e] at he;obtain rfl := Option.some.inj he
        exact branch_cases.mpr (Or.inr (Or.inl ⟨l,il v dl sl zl (fun i hi => hm i (mem_union_left _ hi)) e,rfl⟩))
    · have nl : z∉labels l := fun hh => disjoint_left.mp dis hh zr
      rw [eraseLeaf,erase_absent z l nl] at he
      cases e : eraseLeaf z r with
      | none =>
        obtain rfl := none_leaf z r dr e
        rw [e] at he;obtain rfl := Option.some.inj he
        exact root_insert z l
      | some v =>
        rw [e] at he;obtain rfl := Option.some.inj he
        exact branch_cases.mpr (Or.inr (Or.inr ⟨r,ir v dr sr zr (fun i hi => hm i (mem_union_right _ hi)) e,rfl⟩))

def optLabels : Option (Tree α) → Finset α
  | none => ∅
  | some t => labels t

private theorem join_labels (a b : Option (Tree α)) :
    optLabels (join a b)=optLabels a∪optLabels b := by
  cases a <;> cases b <;> simp [join,optLabels,labels]

theorem erased_labels (z : α) (u : Tree α) : optLabels (eraseLeaf z u)=(labels u).erase z := by
  induction u with
  | leaf x => by_cases h : x=z <;> simp [eraseLeaf,optLabels,labels,h,Ne.symm]
  | fork l r il ir => simp [eraseLeaf,join_labels,il,ir,labels,erase_union_distrib]

theorem canonical_sorted (t : Tree α) (hd : distinct t) : sorted (orient t) := by
  have eq (a : Tree α) : leastLabel (orient a) = leastLabel a := by
    unfold leastLabel;congr 1;exact (same_labels (orient_same a)).symm
  induction t with
  | leaf a => trivial
  | fork l r il ir =>
    obtain ⟨dis,dl,dr⟩ := hd
    have hn : leastLabel l≠leastLabel r := fun h => disjoint_left.mp dis (least_mem l) (h ▸ least_mem r)
    unfold orient
    split
    · rename_i h;exact ⟨by simpa [eq] using h,il dl,ir dr⟩
    · rename_i h;exact ⟨by simpa [eq] using (lt_of_le_of_ne (le_of_not_gt h) hn.symm),ir dr,il dl⟩

/-- List the missing labels in deletion order, largest first. -/
def extend (t : Tree α) : List α → Finset (Tree α)
  | [] => {t}
  | z::zs => (extend t zs).biUnion (insertLeaf z)

def removeAll : List α → Tree α → Option (Tree α)
  | [],u => some u
  | z::zs,u => (eraseLeaf z u).bind (removeAll zs)

def scope (t : Tree α) (zs : List α) := labels t∪zs.toFinset

private theorem scope_cons (t : Tree α) (z : α) (zs : List α) :
    scope t (z::zs)=insert z (scope t zs) := by ext i;simp [scope,or_comm,or_assoc,or_left_comm]

def orderedAdds (t : Tree α) : List α → Prop
  | [] => True
  | z::zs => (∀i∈scope t zs,i<z) ∧ orderedAdds t zs

theorem extend_spec (t : Tree α) (dt : distinct t) (st : sorted t) (zs : List α) (hv : orderedAdds t zs)
    (u : Tree α) :
    u∈extend t zs ↔ labels u=scope t zs ∧ distinct u ∧ sorted u ∧ removeAll zs u=some t := by
  induction zs generalizing u with
  | nil =>
    simp only [extend,mem_singleton,scope,List.toFinset_nil,union_empty,removeAll,Option.some.injEq]
    constructor
    · rintro rfl;exact ⟨rfl,dt,st,rfl⟩
    · exact fun h => h.2.2.2
  | cons z zs ih =>
    obtain ⟨hm,hvalid⟩ := hv
    have fresh : z∉scope t zs := fun h => (lt_irrefl _) (hm z h)
    rw [extend,mem_biUnion,scope_cons]
    constructor
    · rintro ⟨v,hv,hu⟩
      obtain ⟨lab,dv,sv,drop⟩ := (ih hvalid v).mp hv
      have hh := insert_flags v u hu (fun i hi => hm i (lab ▸ hi))
      have er := undo_insert z v u (lab ▸ fresh) hu
      exact ⟨(inserted_labels _ _ _ hu).trans (congrArg (insert z) lab),hh.1.mpr dv,hh.2.mpr sv,
        by simpa only [removeAll,er,Option.bind_some] using drop⟩
    · rintro ⟨lab,du,su,drop⟩
      cases e : eraseLeaf z u with
      | none => simp [removeAll,e] at drop
      | some v =>
        have lv := erased_labels z u
        simp only [e,optLabels,lab,erase_insert fresh] at lv
        have new : u∈insertLeaf z v := recover_insertion z u v du su (lab ▸ mem_insert_self _ _)
          (by intro i hi;rw [lab,mem_insert] at hi;rcases hi with rfl|h;exact le_rfl;exact (hm i h).le) e
        have flags := insert_flags v u new (fun i hi => hm i (lv ▸ hi))
        exact ⟨v,(ih hvalid v).mpr ⟨lv,flags.1.mp du,flags.2.mp su,by simpa only [removeAll,e,Option.bind_some] using drop⟩,new⟩

theorem extend_vertices (t : Tree α) (zs : List α) {u : Tree α} (hu : u∈extend t zs) :
    vertices u=vertices t+2*zs.length := by
  induction zs generalizing u with
  | nil => obtain rfl := mem_singleton.mp hu;simp
  | cons z zs ih =>
    obtain ⟨v,hv,hi⟩ := mem_biUnion.mp hu
    rw [inserted_vertices _ _ _ hi,ih hv,List.length_cons];omega

theorem vertices_labels (t : Tree α) (hd : distinct t) : vertices t+1=2*(labels t).card := by
  induction t with
  | leaf x => simp [vertices,labels]
  | fork l r il ir =>
    obtain ⟨dis,dl,dr⟩ := hd
    rw [labels,card_union_of_disjoint dis,vertices]
    have a := il dl;have b := ir dr;omega

theorem completion_count (t : Tree α) (dt : distinct t) (st : sorted t) (zs : List α) (hv : orderedAdds t zs) :
    (extend t zs).card = ∏ j∈range zs.length, (vertices t+2*j) := by
  induction zs with
  | nil => simp [extend]
  | cons z zs ih =>
    obtain ⟨hm,hvalid⟩ := hv
    have fresh (u) (hu : u∈extend t zs) : z∉labels u := by
      rw [((extend_spec t dt st zs hvalid u).mp hu).1]
      exact fun h => (lt_irrefl z) (hm z h)
    have HD : (↑(extend t zs) : Set (Tree α)).PairwiseDisjoint (insertLeaf z) := by
      intro a ha b hb ne
      apply disjoint_left.mpr
      intro u hua hub
      exact ne (Option.some.inj ((undo_insert _ _ _ (fresh a ha) hua).symm.trans (undo_insert _ _ _ (fresh b hb) hub)))
    rw [extend,card_biUnion HD,List.length_cons,prod_range_succ]
    have term (u) (hu : u∈extend t zs) :
        (insertLeaf z u).card=vertices t+2*zs.length := (insert_count _ _ (fresh u hu)).trans (extend_vertices t zs hu)
    rw [sum_congr rfl term,sum_const,nsmul_eq_mul,ih hvalid]
    simp

/-- In particular no ordered mirror images are counted twice: the
least-label normalization is the same one used by the triplet generator. -/
theorem canonical_completions (t : Tree α) (dt : distinct t) (st : sorted t) (zs : List α)
    (hv : orderedAdds t zs) (u : Tree α) :
    u∈extend t zs ↔ labels u=scope t zs ∧ distinct u ∧ orient u=u ∧ removeAll zs u=some t := by
  rw [extend_spec t dt st zs hv]
  constructor
  · rintro ⟨h,d,s,p⟩;exact ⟨h,d,sorted_orient u s,p⟩
  · rintro ⟨h,d,s,p⟩;exact ⟨h,d,s ▸ canonical_sorted u d,p⟩

/-- Delete every rejected leaf in one pass, suppressing every exposed unary
vertex (including an old root) and discarding an emptied component. -/
def trim (keep : α→Bool) : Tree α → Option (Tree α)
  | .leaf a => if keep a then some (.leaf a) else none
  | .fork l r => join (trim keep l) (trim keep r)

omit [LinearOrder α] in
private theorem trim_join (k : α→Bool) (a b : Option (Tree α)) :
    (join a b).bind (trim k)=join (a.bind (trim k)) (b.bind (trim k)) := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => change trim k b=join none (trim k b);cases trim k b <;> rfl
  | some a =>
    cases b with
    | none => change trim k a=join (trim k a) none;cases trim k a <;> rfl
    | some b => rfl

omit [LinearOrder α] in
private theorem trim_all (t : Tree α) : trim (fun _ => true) t=some t := by
  induction t with
  | leaf a => simp [trim]
  | fork l r il ir => simp [trim,il,ir,join]

omit [LinearOrder α] in
private theorem trim_comp (k h : α→Bool) (t : Tree α) :
    (trim k t).bind (trim h)=trim (fun i => k i && h i) t := by
  induction t with
  | leaf a => cases hk : k a <;> simp [trim,hk]
  | fork l r il ir => simp only [trim,trim_join,il,ir]

private theorem erase_trim (z : α) (t : Tree α) : eraseLeaf z t=trim (fun i => decide (i≠z)) t := by
  induction t with
  | leaf a => by_cases h : a=z <;> simp [eraseLeaf,trim,h]
  | fork l r il ir => simp [eraseLeaf,trim,il,ir]

theorem remove_as_trim (zs : List α) (t : Tree α) :
    removeAll zs t=trim (fun x => decide (x∉zs)) t := by
  induction zs generalizing t with
  | nil => simp [removeAll,trim_all]
  | cons z zs ih =>
    rw [removeAll,erase_trim]
    simp_rw [show removeAll zs=trim (fun x => decide (x∉zs)) by funext t;exact ih t,trim_comp]
    congr 1
    funext x;by_cases a : x=z <;> by_cases b : x∈zs <;> simp [a,b] at *

private theorem trim_congr (t : Tree α) (h k : α→Bool) (hh : ∀x∈labels t,h x=k x) : trim h t=trim k t := by
  induction t with
  | leaf a => simp [trim,hh a (by simp [labels])]
  | fork l r il ir => simp [trim,il (fun i hi => hh i (mem_union_left _ hi)),
                                  ir (fun i hi => hh i (mem_union_right _ hi))]

private theorem no_old_add (t : Tree α) (zs : List α) (hv : orderedAdds t zs) :
    ∀i∈labels t,i∉zs := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    intro i hi
    obtain ⟨hm,vs⟩ := hv
    simp [ne_of_lt (hm i (mem_union_left _ hi)),ih vs i hi]

/-- Exact agreement with the original observable: restrict the whole
completed tree to its observed labels. The output uses the existing
canonical representative of an unordered binary tree. -/
theorem observed_skeleton_iff (t : Tree α) (dt : distinct t) (st : sorted t) (zs : List α)
    (hv : orderedAdds t zs) (u : Tree α) :
    u∈extend t zs ↔ labels u=scope t zs ∧ distinct u ∧ orient u=u ∧
      trim (fun i => decide (i∈labels t)) u=some t := by
  rw [canonical_completions _ dt st _ hv,remove_as_trim]
  have eq (lab : labels u=scope t zs) :
      trim (fun x => decide (x∉zs)) u=trim (fun i => decide (i∈labels t)) u := by
    apply trim_congr
    intro i hi
    by_cases h : i∈labels t
    · simp [h,no_old_add t zs hv i h]
    · have mem : i∈scope t zs := lab ▸ hi
      have hz : i∈zs := List.mem_toFinset.mp ((mem_union.mp mem).resolve_left h)
      simp [h,hz]
  constructor <;> rintro ⟨l,d,s,e⟩ <;> refine ⟨l,d,s,?_⟩
  · rw [←eq l];exact e
  · rw [eq l];exact e

theorem count_by_leaf_number (t : Tree α) (dt : distinct t) (st : sorted t) (zs : List α)
    (hv : orderedAdds t zs) :
    (extend t zs).card = ∏ j∈range zs.length,(2*((labels t).card+j)-1) := by
  rw [completion_count t dt st zs hv]
  apply prod_congr rfl
  intro j _
  have h := vertices_labels t dt;omega

theorem inserted_mass (w : α→ℕ) (z : α) (t u : Tree α) (hu : u∈insertLeaf z t) :
    (massDepth w u).1=(massDepth w t).1+w z := by
  induction t generalizing u with
  | leaf a => obtain rfl := mem_singleton.mp hu;rfl
  | fork l r il ir =>
    rcases branch_cases.mp hu with rfl|⟨v,hv,rfl⟩|⟨v,hv,rfl⟩ <;> simp only [massDepth]
    · rw [il _ hv];omega
    · rw [ir _ hv];omega

/-- Count target weighted depths recursively on the old tree for the
last missing label. The offset includes the path and unaffected sibling. -/
def siteWays (w : α→ℕ) (z : α) (D : ℕ) : Tree α → ℕ → ℕ
  | .leaf x,b => if w x+w z+b=D then 1 else 0
  | .fork l r,b =>
    let M := (massDepth w l).1+(massDepth w r).1+w z
    let d := (massDepth w (.fork l r)).2
    (if d+M+b=D then 1 else 0)+
      (siteWays w z D l ((massDepth w r).2+M+b)+siteWays w z D r ((massDepth w l).2+M+b))

theorem siteWays_spec (w : α→ℕ) (z : α) (D : ℕ) (t : Tree α) (fresh : z∉labels t) (offset : ℕ) :
    siteWays w z D t offset =
      ∑u∈insertLeaf z t, if (massDepth w u).2+offset=D then 1 else 0 := by
  induction t generalizing offset with
  | leaf x => simp only [siteWays,insertLeaf,sum_singleton,massDepth,Nat.zero_add,Nat.add_zero]
  | fork l r il ir =>
    have fl : z∉labels l := fun hh => fresh (mem_union_left _ hh)
    have fr : z∉labels r := fun hh => fresh (mem_union_right _ hh)
    rw [insertion_sum z l r fresh]
    simp only [siteWays,il fl,ir fr,massDepth,Nat.add_zero]
    congr 1
    · simp only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add]
    · congr 1
      · apply sum_congr rfl;intro v hv
        simp only [inserted_mass w z l v hv,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
      · apply sum_congr rfl;intro v hv
        simp only [inserted_mass w z r v hv,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

def depthCount (w : α→ℕ) (t : Tree α) (zs : List α) (D : ℕ) :=
  ((extend t zs).filter (fun u => (massDepth w u).2=D)).card

theorem depth_count_recurrence (w : α→ℕ) (t : Tree α) (dt : distinct t) (st : sorted t)
    (z : α) (zs : List α) (hv : orderedAdds t (z::zs)) (D : ℕ) :
    depthCount w t (z::zs) D = ∑v∈extend t zs,siteWays w z D v 0 := by
  obtain ⟨hm,hs⟩ := hv
  have fresh (u) (hu : u∈extend t zs) : z∉labels u := by
    rw [((extend_spec t dt st zs hs u).mp hu).1]
    exact fun h => (lt_irrefl _) (hm z h)
  have hd : (↑(extend t zs) : Set (Tree α)).PairwiseDisjoint (insertLeaf z) := by
    intro a ha b hb ne
    apply disjoint_left.mpr
    intro u hua hub
    exact ne (Option.some.inj ((undo_insert _ _ _ (fresh a ha) hua).symm.trans (undo_insert _ _ _ (fresh b hb) hub)))
  rw [depthCount,card_filter,extend,sum_biUnion hd]
  apply sum_congr rfl;intro v hv
  simp only [siteWays_spec w z D v (fresh v hv),Nat.add_zero]

omit [LinearOrder α] in
/-- In the equal-weight compressed state the labels remain distinguishable:
the first child of two distinguishable children gets any j of them. -/
theorem label_choices (S : Finset α) (j : ℕ) :
    (S.powersetCard j).card=S.card.choose j := card_powersetCard _ _

/-- A pure missing subtree has unordered children. Force its smallest (or
any prescribed) label into the first child to count each split just once. -/
theorem anchored_label_choices (S : Finset α) (a : α) (ha : a∈S) (j : ℕ) (hj : 0<j) :
    ((S.powersetCard j).filter (fun L => a∈L)).card=(S.card-1).choose (j-1) := by
  let A := (S.erase a).powersetCard (j-1)
  have seteq : (S.powersetCard j).filter (fun L => a∈L) = A.image (insert a) := by
    ext L
    constructor
    · intro h
      obtain ⟨hL,haL⟩ := mem_filter.mp h
      obtain ⟨sub,size⟩ := mem_powersetCard.mp hL
      exact mem_image.mpr ⟨L.erase a,mem_powersetCard.mpr
        ⟨erase_subset_erase a sub,by rw [card_erase_of_mem haL,size]⟩,insert_erase haL⟩
    · intro h
      obtain ⟨K,hK,rfl⟩ := mem_image.mp h
      obtain ⟨sub,size⟩ := mem_powersetCard.mp hK
      have no : a∉K := fun hab => not_mem_erase a S (sub hab)
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset ha (sub.trans (erase_subset _ _)),
        by rw [card_insert_of_not_mem no,size];omega⟩,mem_insert_self _ _⟩
  rw [seteq,card_image_of_injOn]
  · simp [A,card_erase_of_mem ha]
  · intro K hk L hl eq
    have nk : a∉K := fun h => not_mem_erase a S ((mem_powersetCard.mp hk).1 h)
    have nl : a∉L := fun h => not_mem_erase a S ((mem_powersetCard.mp hl).1 h)
    simpa only [erase_insert nk,erase_insert nl] using congrArg (fun s : Finset α => s.erase a) eq

def afterLabels (X : Finset α) : List α → Prop
  | [] => True
  | z::zs => (∀i∈X∪zs.toFinset,i<z) ∧ afterLabels X zs

private theorem ordered_from (t : Tree α) (zs : List α) : afterLabels (labels t) zs ↔ orderedAdds t zs := by
  induction zs with
  | nil => rfl
  | cons z zs ih => simp only [afterLabels,orderedAdds,scope,ih]

/-- Apply the placement result to *all* observed binary trees compatible
with positive triplets and required or forbidden observed clades. -/
def withEvidence (e : Evidence α) (X : Finset α) (zs : List α) :=
  (unordered e X).biUnion (fun t => extend t zs)

theorem evidence_spec (e : Evidence α) (X : Finset α) (zs : List α)
    (hne : ∀g∈e.required,g.Nonempty) (hz : afterLabels X zs) (u : Tree α) :
    u∈withEvidence e X zs ↔ labels u=X∪zs.toFinset ∧ distinct u ∧ orient u=u ∧
      ∃t∈unordered e X,trim (fun i => decide (i∈X)) u=some t := by
  simp only [withEvidence,mem_biUnion]
  constructor
  · rintro ⟨t,ht,hu⟩
    obtain ⟨lab,dt,_,st⟩ := (unordered_spec e hne X t).mp ht
    obtain ⟨l,d,s,p⟩ := (observed_skeleton_iff t dt (st ▸ canonical_sorted t dt) zs
      ((ordered_from t zs).mp (lab ▸ hz)) u).mp hu
    exact ⟨by simpa only [scope,lab] using l,d,s,t,ht,by simpa only [lab] using p⟩
  · rintro ⟨l,d,s,t,ht,p⟩
    obtain ⟨lab,dt,_,st⟩ := (unordered_spec e hne X t).mp ht
    refine ⟨t,ht,(observed_skeleton_iff t dt (st ▸ canonical_sorted t dt) zs
      ((ordered_from t zs).mp (lab ▸ hz)) u).mpr ?_⟩
    exact ⟨by simpa [scope,lab] using l,d,s,by simpa only [lab] using p⟩

theorem evidence_count (e : Evidence α) (X : Finset α) (zs : List α)
    (hne : ∀g∈e.required,g.Nonempty) (hz : afterLabels X zs) :
    (withEvidence e X zs).card=(unordered e X).card*∏j∈range zs.length,(2*(X.card+j)-1) := by
  have props (t : Tree α) (ht : t∈unordered e X) : labels t=X ∧ distinct t ∧ sorted t ∧ orderedAdds t zs := by
    obtain ⟨lab,dt,_,st⟩ := (unordered_spec e hne X t).mp ht
    exact ⟨lab,dt,st ▸ canonical_sorted t dt,(ordered_from t zs).mp (lab ▸ hz)⟩
  have hd : (↑(unordered e X) : Set (Tree α)).PairwiseDisjoint (fun t => extend t zs) := by
    intro a ha b hb ne
    obtain ⟨_,da,sa,va⟩ := props a ha
    obtain ⟨_,db,sb,vb⟩ := props b hb
    apply disjoint_left.mpr;intro u hua hub
    exact ne (Option.some.inj (((extend_spec a da sa zs va u).mp hua).2.2.2.symm.trans
      (((extend_spec b db sb zs vb u).mp hub).2.2.2)))
  have card (t : Tree α) (ht : t∈unordered e X) :
      (extend t zs).card=∏j∈range zs.length,(2*(X.card+j)-1) := by
    obtain ⟨lab,dt,st,vt⟩ := props t ht
    simpa only [lab] using count_by_leaf_number t dt st zs vt
  rw [withEvidence,card_biUnion hd,sum_congr rfl card,sum_const,nsmul_eq_mul]
  simp

private def exampleTree : Tree ℕ := .fork (.fork (.leaf 0) (.leaf 1)) (.leaf 2)
private def weights : ℕ → ℕ
  | 0 => 1
  | 1 => 7
  | 2 => 6
  | _ => 4

theorem four_leaf_placements :
    (extend exampleTree [3]).card=5 ∧
    (extend exampleTree [3]).image (fun u => (massDepth weights u).2)={35,36,38,40,41} ∧
    depthCount weights exampleTree [3] 35=1 ∧ depthCount weights exampleTree [3] 41=1 := by decide +kernel

theorem two_missing_ties :
    (extend exampleTree [4,3]).card=35 ∧
    (∀u∈extend exampleTree [4,3],49≤(massDepth weights u).2 ∧ (massDepth weights u).2≤64) ∧
    depthCount weights exampleTree [4,3] 49=2 ∧ depthCount weights exampleTree [4,3] 64=2 := by decide +kernel

end RootedTriplets.Placement
