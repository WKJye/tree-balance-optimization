import ExtensionExtremaExchange

/-! Transfer the entropy comparison to genuine local rewiring operations and
global extrema. Children have arbitrary ordering, and leaf multisets retain repeats. -/
noncomputable section
namespace ExtensionExtrema.Exchange.Tree
open WeightedBroom Real Chord

def children : Tree → List Tree
  | .leaf _ => []
  | .branch _ a b f => a::b::List.ofFn f

def join : List Tree → Tree
  | [] => .leaf ⟨1, by norm_num⟩
  | [a] => a
  | a::b::l => .branch l.length a b (fun i => l.get i)

def masses (l : List Tree) := l.map Tree.mass
def cost (r : ℝ) (t : Tree) := t.num-r*t.den

private theorem tail_sum {α : Type*} [AddCommMonoid α] (l : List Tree) (f : Tree → α) :
    (∑ i : Fin l.length, f (l.get i)) = (l.map f).sum := by
  rw [←Fin.sum_ofFn]
  change (List.ofFn (f ∘ l.get)).sum = _
  rw [←List.map_ofFn]; simp

theorem mass_join (l : List Tree) (hl : 2 ≤ l.length) : (join l).mass = (masses l).sum := by
  match l with
  | [] | [_] => simp at hl
  | a::b::l => simp only [join,mass,masses,List.map_cons,List.sum_cons,tail_sum]; ring

theorem leaves_join (l : List Tree) (hl : 2 ≤ l.length) :
    (join l).leaves = (l.map leaves).sum := by
  match l with
  | [] | [_] => simp at hl
  | a::b::l => simp only [join,leaves,List.map_cons,List.sum_cons,tail_sum]; abel

theorem cost_join (r : ℝ) (l : List Tree) (hl : 2 ≤ l.length) :
    cost r (join l) = invLog l.length * entropy (masses l) - r*(masses l).sum + (l.map (cost r)).sum := by
  match l with
  | [] | [_] => simp at hl
  | a::b::l =>
    have hs : (l.map (cost r)).sum = (l.map num).sum-r*(l.map den).sum := by
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons,List.sum_cons]
        rw [cost, ih (by simp)]
        ring
    have he := tail_sum l (fun t => h t.mass)
    simp only [cost,join,num,den,mass,masses,List.map_cons,List.sum_cons,List.map_map,
      Function.comp_def, tail_sum, List.length_cons,Nat.cast_add,Nat.cast_one,invLog,entropy,
      div_eq_mul_inv,hs,he]
    ring_nf

private theorem join_perm {u v : List Tree} (hp : u.Perm v) (hu : 2≤u.length) (r : ℝ) :
    (join u).mass = (join v).mass ∧ (join u).leaves = (join v).leaves ∧
    cost r (join u) = cost r (join v) := by
  have hv := hp.length_eq ▸ hu
  have hm := (hp.map mass).sum_eq
  have he := ((hp.map mass).map h).sum_eq
  simp only [mass_join _ hu,mass_join _ hv,leaves_join _ hu,leaves_join _ hv,cost_join _ _ hu,
    cost_join _ _ hv, masses,entropy, hp.length_eq,hm,he, (hp.map (cost r)).sum_eq,
    (hp.map leaves).sum_eq,and_self]

def sameBetter (r : ℝ) (u t : Tree) :=
    u.mass = t.mass ∧ u.leaves = t.leaves ∧ cost r u < cost r t

/-- Flatten both levels, or keep a binary root above a single lightest block
and one new star. One of the two constructed trees strictly improves the objective. -/
theorem flatten_or_split (r : ℝ) (o i rest : List Tree) (m : Tree)
    (ho : 2 ≤ o.length) (hi : 2 ≤ i.length)
    (perm : (o++i).Perm (m::rest))
    (hmin : ∀ t ∈ o++i, m.mass ≤ t.mass) :
    let old := join (join i :: o)
    sameBetter r (join (o++i)) old ∨ sameBetter r (join [m,join rest]) old := by
  let O := masses o
  let I := masses i
  let R := masses rest
  have om : 2 ≤ O.length := by simpa [O,masses] using ho
  have im : 2 ≤ I.length := by simpa [I,masses] using hi
  have mperm := perm.map Tree.mass
  change ((o++i).map Tree.mass).Perm ((m::rest).map Tree.mass) at mperm
  simp only [List.map_append,List.map_cons] at mperm
  have lo : ∀ x ∈ O, m.mass ≤ x := by
    intro x hx; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    exact hmin t (List.mem_append_left _ ht)
  have li : ∀ x ∈ I, m.mass ≤ x := by
    intro x hx; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    exact hmin t (List.mem_append_right _ ht)
  have sign := rewiring_choice O I R m.mass r m.mass_pos mperm lo li om im
  have plen := perm.length_eq
  simp only [List.length_append,List.length_cons] at plen
  have hrest : 2 ≤ rest.length := by omega
  have hj : 2 ≤ (join i::o).length := by simp; omega
  have hflat : 2 ≤ (o++i).length := by simp; omega
  have hsplit : 2 ≤ [m,join rest].length := by simp
  have hmass := (perm.map mass).sum_eq
  have hleaves := (perm.map leaves).sum_eq
  have hcost := (perm.map (cost r)).sum_eq
  simp only [List.map_cons,List.sum_cons,List.map_append,List.sum_append] at hmass hleaves hcost
  have h0 : (join (join i::o)).mass = I.sum+O.sum := by
    simp only [mass_join _ hj,masses,List.map_cons,List.sum_cons,mass_join _ hi]; rfl
  have h1 : (join (o++i)).mass = I.sum+O.sum := by
    simp only [mass_join _ hflat,masses,List.map_append,List.sum_append]; exact add_comm _ _
  have h2 : (join [m,join rest]).mass = I.sum+O.sum := by
    simp only [mass_join _ hsplit,masses,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      mass_join _ hrest]
    dsimp only [I,O,masses]; linarith
  have hl0 : (join (join i::o)).leaves = (i.map leaves).sum+(o.map leaves).sum := by
    simp only [leaves_join _ hj,List.map_cons,List.sum_cons,leaves_join _ hi]
  have hl1 : (join (o++i)).leaves = (i.map leaves).sum+(o.map leaves).sum := by
    simp only [leaves_join _ hflat,List.map_append,List.sum_append]; abel
  have hl2 : (join [m,join rest]).leaves = (i.map leaves).sum+(o.map leaves).sum := by
    simp only [leaves_join _ hsplit,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      leaves_join _ hrest]; rw [←hleaves,add_comm]
  let C := (o.map (cost r)).sum+(i.map (cost r)).sum
  have co : cost r (join (join i::o)) = oldA O I-r*(I.sum+O.sum+I.sum)+C := by
    simp only [cost_join _ _ hj,cost_join _ _ hi,masses,List.map_cons,List.sum_cons,mass_join _ hi,
      List.length_cons,Nat.cast_add,Nat.cast_one,O,I,C,oldA,List.length_map]
    ring
  have cf : cost r (join (o++i)) = flatA O I-r*(I.sum+O.sum)+C := by
    simp only [cost_join _ _ hflat,masses,List.map_append,List.sum_append,List.length_append,
      Nat.cast_add,O,I,C,flatA,List.length_map]
    ring
  have cs : cost r (join [m,join rest]) = splitA m.mass R-r*(2*(I.sum+O.sum)-m.mass)+C := by
    simp only [cost_join _ _ hsplit,cost_join _ _ hrest,masses,List.map_cons,List.sum_cons,List.map_nil,
      List.sum_nil,add_zero,mass_join _ hrest,R,O,I,C,splitA,List.length_map,List.length_cons,
      List.length_nil,Nat.cast_zero,Nat.cast_add,Nat.cast_one,zero_add,show (1:ℝ)+1=2 by norm_num]
    dsimp only [masses] at *
    linarith only [hcost,show r*((o.map mass).sum+(i.map mass).sum)=r*(m.mass+(rest.map mass).sum) from congrArg (r*·) hmass]
  rcases sign with yes | yes
  · left; exact ⟨h1.trans h0.symm,hl1.trans hl0.symm,by rw [cf,co]; linarith⟩
  · right; exact ⟨h2.trans h0.symm,hl2.trans hl0.symm,by rw [cs,co]; linarith⟩

def IsLeaf : Tree → Prop
  | .leaf _ => True
  | .branch .. => False

def BroomShape : Tree → Prop
  | .leaf _ => True
  | .branch 0 a b _ => (IsLeaf a ∧ b.BroomShape) ∨ (a.BroomShape ∧ IsLeaf b)
  | .branch (_+1) a b rest => IsLeaf a ∧ IsLeaf b ∧ ∀ i, IsLeaf (rest i)

private theorem minimum_block (l : List Tree) (hl : l ≠ []) :
    ∃ m : Tree, ∃ rest, l.Perm (m::rest) ∧ ∀ x ∈ l, m.mass ≤ x.mass := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases h : l=[]
    · subst l; exact ⟨a,[],.refl _,by simp⟩
    · obtain ⟨m,rest,he,hm⟩ := ih h
      rcases le_total a.mass m.mass with hle | hle
      · exact ⟨a,l,.refl _, by simpa using (fun x hx => hle.trans (hm x hx) : ∀ x ∈ l, a.mass ≤ x.mass)⟩
      · exact ⟨m,a::rest,(he.cons a).trans (.swap ..),by simpa using And.intro hle hm⟩

private theorem join_children_branch (k : ℕ) (a b : Tree) (f : Fin k → Tree) :
    join (children (branch k a b f)) = branch k a b f := by
  change branch (List.ofFn f).length a b _ = branch k a b f
  have e : (⟨(List.ofFn f).length,(List.ofFn f).get⟩ : Σ n, Fin n → Tree) = ⟨k,f⟩ :=
    Fin.sigma_eq_of_eq_comp_cast List.length_ofFn (funext fun i => List.get_ofFn f i)
  exact congrArg (fun v : Σ n, Fin n → Tree => branch v.1 a b v.2) e

/-- Any nonterminal multifurcation admits a strictly better tree: reorient the
chosen internal child, find a lightest exposed block and use flatten_or_split. -/
theorem nonterminal_multifurcation (r : ℝ) (l : List Tree) (hl : 3 ≤ l.length)
    (x : Tree) (hx : x ∈ l) (hinner : ¬IsLeaf x) :
    ∃ t : Tree, sameBetter r t (join l) := by
  classical
  cases x with
  | leaf w => exact (hinner trivial).elim
  | branch k a b f =>
    let x := branch k a b f
    let i := children x
    let o := l.erase x
    have eqx : join i = x := join_children_branch k a b f
    have pi : l.Perm (x :: o) := List.perm_cons_erase hx
    have plen := pi.length_eq
    change l.length = o.length+1 at plen
    have ho : 2≤o.length := by omega
    have hi : 2 ≤ i.length := by simp [i,x,children]
    have hj : 2≤l.length := by omega
    have hne : o++i ≠ [] := by
      intro he; have := congrArg List.length he; simp only [List.length_append,List.length_nil] at this; omega
    obtain ⟨m,rest,pm,hlow⟩ := minimum_block _ hne
    have changeRoot := join_perm pi hj r
    obtain h | h := flatten_or_split r o i rest m ho hi pm hlow
    all_goals
      rw [eqx] at h
      exact ⟨_,h.1.trans changeRoot.1.symm,h.2.1.trans changeRoot.2.1.symm,
        h.2.2.trans_eq changeRoot.2.2.symm⟩

private theorem binary_flip (r : ℝ) (x y : Tree) (f : Fin 0 → Tree) :
    (branch 0 x y f).mass = (branch 0 y x f).mass ∧
    (branch 0 x y f).leaves = (branch 0 y x f).leaves ∧
    cost r (branch 0 x y f) = cost r (branch 0 y x f) := by
  have hm : (branch 0 x y f).mass = (branch 0 y x f).mass := by simp only [mass]; ring
  have hn : (branch 0 x y f).num = (branch 0 y x f).num := by simp only [num,hm,div_eq_mul_inv]; ring
  have hd : (branch 0 x y f).den = (branch 0 y x f).den := by simp only [den,hm]; ring
  exact ⟨hm, by simp only [leaves,add_comm x.leaves y.leaves],by simp [cost,hn,hd]⟩

private theorem better_lower {r : ℝ} (hr : 0 < r) (q : ℕ) (x y z : Tree) (f : Fin 0 → Tree)
    (g : Fin q → Tree) (h : (branch q y z g).mass ≤ x.mass) :
    sameBetter r (twoLevel 0 q y x z f g) (twoLevel 0 q x y z f g) := by
  have hy : y.mass < (branch q y z g).mass := by
    change y.mass < y.mass+z.mass+_
    linarith [z.mass_pos,Finset.sum_nonneg (s:=Finset.univ) (fun i _ => (g i).mass_pos.le)]
  have hxy := hy.trans_le h
  have hn := exchange_num_nonpos (Nat.zero_le q) x y z f g hxy.le
  have hd := exchange_den 0 q x y z f g
  refine ⟨exchange_mass ..,exchange_leaves ..,?_⟩
  unfold cost
  have hdd : (twoLevel 0 q x y z f g).den < (twoLevel 0 q y x z f g).den := by linarith
  linarith only [hn,mul_lt_mul_of_pos_left hdd hr]

private theorem binary_doubly_internal {r : ℝ} (hr : 0 < r) (a b : Tree) (f : Fin 0 → Tree)
    (ha : ¬IsLeaf a) (hb : ¬IsLeaf b) : ∃ u : Tree, sameBetter r u (branch 0 a b f) := by
  cases a with
  | leaf _ => exact (ha trivial).elim
  | branch p l z g =>
    cases b with
    | leaf _ => exact (hb trivial).elim
    | branch q v w j =>
      let A := branch p l z g
      let B := branch q v w j
      rcases le_total B.mass A.mass with h | h
      · exact ⟨_,better_lower hr q A v w f j h⟩
      · have hB := better_lower hr p B l z f g h
        have flip := binary_flip r B A f
        exact ⟨_,hB.1.trans flip.1,hB.2.1.trans flip.2.1,hB.2.2.trans_eq flip.2.2⟩

private theorem lift_left {r : ℝ} {s a : Tree} (b : Tree) (f : Fin 0 → Tree)
    (hi : sameBetter r s a) : sameBetter r (branch 0 s b f) (branch 0 a b f) := by
  have hm : (branch 0 s b f).mass = (branch 0 a b f).mass := by simp only [mass,hi.1]
  have he : (branch 0 s b f).leaves = (branch 0 a b f).leaves := by simp only [leaves,hi.2.1]
  refine ⟨hm,he,?_⟩
  have hcost := hi.2.2
  unfold cost at *
  simp only [num,den,hm,hi.1]
  linarith only [hcost]

private theorem lift_right {r : ℝ} {s b : Tree} (a : Tree) (f : Fin 0 → Tree)
    (hi : sameBetter r s b) : sameBetter r (branch 0 a s f) (branch 0 a b f) := by
  have h := lift_left a f hi
  have f1 := binary_flip r a s f
  have f2 := binary_flip r b a f
  exact ⟨f1.1.trans (h.1.trans f2.1),f1.2.1.trans (h.2.1.trans f2.2.1),
    f1.2.2.trans_lt (h.2.2.trans_eq f2.2.2)⟩

/-- Global structural theorem, constructive in its alternative: every non-broom
has a strictly better competitor with the same multiset of arbitrary positive leaf
masses for every r>0. -/
theorem improvement_of_not_broom {r : ℝ} (hr : 0 < r) (t : Tree) (ht : ¬ t.BroomShape) :
    ∃ u : Tree, sameBetter r u t := by
  classical
  induction t with
  | leaf w => exact (ht trivial).elim
  | branch k a b f ia ib _ =>
    cases k with
    | zero =>
      by_cases ha : IsLeaf a
      · have hbb : ¬ b.BroomShape := fun hb => ht (Or.inl ⟨ha,hb⟩)
        obtain ⟨s,hs⟩ := ib hbb
        exact ⟨_,lift_right a f hs⟩
      · by_cases hb : IsLeaf b
        · have hab : ¬ a.BroomShape := fun h => ht (Or.inr ⟨h,hb⟩)
          obtain ⟨s,hs⟩ := ia hab
          exact ⟨_,lift_left b f hs⟩
        · exact binary_doubly_internal hr a b f ha hb
    | succ k =>
      let t := branch (k+1) a b f
      have hl : 3 ≤ t.children.length := by simp [t,children]
      have all : ∃ x ∈ t.children, ¬IsLeaf x := by
        by_contra! hn
        apply ht
        exact ⟨hn a (by simp [t,children]),hn b (by simp [t,children]),
          fun i => hn (f i) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i,rfl⟩)))⟩
      obtain ⟨x,hx,hxx⟩ := all
      obtain ⟨s,hs⟩ := nonterminal_multifurcation r t.children hl x hx hxx
      rw [show join t.children = t from join_children_branch ..] at hs
      exact ⟨s,hs⟩

/-- No restriction to binary trees or to a single heavy leaf. Every global
minimum of the original entropy/depth ratio among trees with the given multiset
of positive leaf masses has a single binary handle and a terminal star. -/
theorem every_minimum_is_broom (t : Tree)
    (hmin : ∀ u : Tree, u.leaves = t.leaves → t.score ≤ u.score) : t.BroomShape := by
  cases t with
  | leaf w => trivial
  | branch k a b f =>
    let t := branch k a b f
    have nt : 0 < t.num := branch_num_pos ..
    have dt : 0 < t.den := branch_den_pos ..
    have sr : 0 < t.score := div_pos nt dt
    by_contra h
    obtain ⟨u,hu⟩ := improvement_of_not_broom sr t h
    have hs := hmin u hu.2.1
    change t.score ≤ u.score at hs
    have ub : t.score * u.den ≤ u.num := by
      rcases u.den_nonneg.eq_or_lt with he | hp
      · rw [←he,mul_zero]; exact u.num_nonneg
      · exact (le_div_iff₀ hp).mp hs
    have z : cost t.score t = 0 := by unfold cost score; field_simp
    have hc := hu.2.2
    rw [z] at hc
    change u.num-t.score*u.den < 0 at hc
    linarith

/-- All child permutations act trivially on mass, leaf multiset and the linear
objective, including while the branch is attached below another node. -/
private theorem replace_right {r : ℝ} {s b : Tree} (a : Tree) (f : Fin 0 → Tree)
    (hm : s.mass=b.mass) (he : s.leaves=b.leaves) (hc : cost r s=cost r b) :
    (branch 0 a s f).mass=(branch 0 a b f).mass ∧
    (branch 0 a s f).leaves=(branch 0 a b f).leaves ∧
    cost r (branch 0 a s f)=cost r (branch 0 a b f) := by
  have em : (branch 0 a s f).mass=(branch 0 a b f).mass := by simp only [mass,hm]
  refine ⟨em,by simp only [leaves,he],?_⟩
  unfold cost at hc ⊢
  simp only [num,den,em,hm]
  linear_combination hc

private theorem shallow_le_child {r : ℝ} (hr : 0<r) (a : Tree) (k : ℕ)
    (b d : Tree) (f : Fin k → Tree) (e : Fin 0 → Tree)
    (minimal : ¬∃ u, sameBetter r u (branch 0 a (branch k b d f) e))
    {y : Tree} (hy : y ∈ (branch k b d f).children) : a.mass ≤ y.mass := by
  classical
  by_contra! hbad
  let B := branch k b d f
  let l := B.children
  have p := List.perm_cons_erase (l:=l) hy
  have hl : 2 ≤ l.length := by simp [l,B,children]
  have joinB : join l = B := join_children_branch k b d f
  cases hh : l.erase y with
  | nil =>
    rw [hh] at p
    have hp := p.length_eq
    simp at hp; omega
  | cons z xs =>
    rw [hh] at p
    have eqB := join_perm p hl r
    rw [joinB] at eqB
    let g := xs.get
    let B' := branch xs.length y z g
    change B.mass=B'.mass ∧ B.leaves=B'.leaves ∧ cost r B=cost r B' at eqB
    have outer := replace_right a e eqB.1.symm eqB.2.1.symm eqB.2.2.symm
    let s := twoLevel 0 xs.length y a z e g
    let t := twoLevel 0 xs.length a y z e g
    have hn := exchange_num_nonpos (Nat.zero_le _) a y z e g hbad.le
    have hd := exchange_den 0 xs.length a y z e g
    change s.num ≤ t.num at hn
    change s.den-t.den=a.mass-y.mass at hd
    have hh : cost r s < cost r t := by
      unfold cost
      linarith only [hn,mul_lt_mul_of_pos_left (show t.den<s.den by linarith) hr]
    apply minimal
    exact ⟨s,(exchange_mass 0 xs.length a y z e g).trans outer.1,
      (exchange_leaves 0 xs.length a y z e g).trans outer.2.1,hh.trans_eq outer.2.2⟩

/-- The terminal star is unordered. At a nonterminal binary handle node the
pendant leaf is no heavier than every leaf below the continuing child. -/
def OrderedBroom : Tree → Prop
  | .leaf _ => True
  | .branch 0 a b _ => (a.IsLeaf ∧ b.IsLeaf) ∨
      (a.IsLeaf ∧ (∀ w ∈ b.leaves, a.mass ≤ w) ∧ b.OrderedBroom) ∨
      (b.IsLeaf ∧ (∀ w ∈ a.leaves, b.mass ≤ w) ∧ a.OrderedBroom)
  | .branch (_+1) a b f => a.IsLeaf ∧ b.IsLeaf ∧ ∀ i, (f i).IsLeaf

private theorem leaf_mass {t : Tree} (ht : t.IsLeaf) {w : ℝ} (hw : w ∈ t.leaves) :
    t.mass = w := by
  cases t with
  | leaf a => simpa [leaves,mass,eq_comm] using hw
  | branch k a b f => contradiction

private theorem mem_leaves_child {k : ℕ} {a b : Tree} {f : Fin k → Tree} {w : ℝ}
    (hw : w ∈ (branch k a b f).leaves) :
    ∃ t ∈ (branch k a b f).children, w ∈ t.leaves := by
  classical
  let l := (branch k a b f).children
  have hl : 2≤l.length := by simp [l,children]
  have hh := leaves_join l hl
  rw [show join l=branch k a b f from join_children_branch ..] at hh
  rw [hh] at hw
  change ∃ t ∈ l, w ∈ t.leaves
  have aux : ∀ L : List Tree, w ∈ (L.map leaves).sum → ∃ t ∈ L, w ∈ t.leaves := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.map_cons,List.sum_cons,Multiset.mem_add]
      rintro (ha|hL)
      · exact ⟨a,by simp,ha⟩
      · obtain ⟨x,hx,hxx⟩ := ih hL
        exact ⟨x,by simp [hx],hxx⟩
  exact aux l hw

/-- In an ordered broom with a branching root, each leaf weight dominates the
mass of some directly attached leaf. This also handles a pure terminal star. -/
private theorem direct_min {k : ℕ} {a b : Tree} {f : Fin k → Tree} {w : ℝ}
    (ho : (branch k a b f).OrderedBroom) (hw : w ∈ (branch k a b f).leaves) :
    ∃ t ∈ (branch k a b f).children, t.mass ≤ w := by
  cases k with
  | zero =>
    have hab : w ∈ a.leaves ∨ w ∈ b.leaves := by simpa [leaves,Multiset.mem_add] using hw
    have ha : a ∈ (branch 0 a b f).children := by simp [children]
    have hb : b ∈ (branch 0 a b f).children := by simp [children]
    rcases ho with h | h | h
    · rcases hab with hA | hB
      · exact ⟨a,ha,(leaf_mass h.1 hA).le⟩
      · exact ⟨b,hb,(leaf_mass h.2 hB).le⟩
    · exact ⟨a,ha,hab.elim (fun hA => (leaf_mass h.1 hA).le) (h.2.1 _)⟩
    · exact ⟨b,hb,hab.elim (h.2.1 _) (fun hB => (leaf_mass h.1 hB).le)⟩
  | succ k =>
    obtain ⟨t,ht,hw⟩ := mem_leaves_child hw
    have allLeaf : ∀ t ∈ (branch (k+1) a b f).children, t.IsLeaf := by
      intro t ht
      simp only [children,List.mem_cons,List.mem_ofFn,Set.mem_range] at ht
      rcases ht with rfl | rfl | ⟨i,rfl⟩
      · exact ho.1
      · exact ho.2.1
      · exact ho.2.2 i
    exact ⟨t,ht,(leaf_mass (allLeaf _ ht) hw).le⟩

private theorem order_below {r : ℝ} (hr : 0<r) (a t : Tree) (e : Fin 0 → Tree)
    (m : ¬∃ u, sameBetter r u (branch 0 a t e))
    (ht : ¬ t.IsLeaf) (ord : t.OrderedBroom) : ∀ w ∈ t.leaves, a.mass ≤ w := by
  cases t with
  | leaf _ => exact (ht trivial).elim
  | branch k b d f =>
    intro w hw
    obtain ⟨u,hu,h⟩ := direct_min ord hw
    exact (shallow_le_child hr a k b d f e m hu).trans h

private theorem ordered_of_linear_min {r : ℝ} (hr : 0<r) (t : Tree)
    (minimal : ¬∃ u, sameBetter r u t) : t.OrderedBroom := by
  classical
  have shape : t.BroomShape := by
    by_contra h
    exact minimal (improvement_of_not_broom hr t h)
  induction t with
  | leaf _ => trivial
  | branch k a b f ia ib _ =>
    cases k with
    | succ k => exact shape
    | zero =>
      have ma : ¬∃ u, sameBetter r u a := by
        rintro ⟨u,hu⟩
        exact minimal ⟨_,lift_left b f hu⟩
      have mb : ¬∃ u, sameBetter r u b := by
        rintro ⟨u,hu⟩
        exact minimal ⟨_,lift_right a f hu⟩
      rcases shape with ⟨ha,sb⟩ | ⟨sa,hb⟩
      · by_cases hb : b.IsLeaf
        · exact Or.inl ⟨ha,hb⟩
        · have ob := ib mb sb
          exact Or.inr (Or.inl ⟨ha,order_below hr a b f minimal hb ob,ob⟩)
      · by_cases ha : a.IsLeaf
        · exact Or.inl ⟨ha,hb⟩
        · have oa := ia ma sa
          have rev : ¬∃ u, sameBetter r u (branch 0 b a f) := by
            rintro ⟨u,hu⟩
            have eq := binary_flip r b a f
            exact minimal ⟨u,hu.1.trans eq.1,hu.2.1.trans eq.2.1,hu.2.2.trans_eq eq.2.2⟩
          exact Or.inr (Or.inr ⟨hb,order_below hr b a f rev ha oa,oa⟩)

/-- E01-1: all global minima at arbitrary positive leaf weights are sorted
brooms. Weak inequalities preserve ties and the order of a star's children is free. -/
theorem every_minimum_is_ordered_broom (t : Tree)
    (hmin : ∀ u : Tree, u.leaves = t.leaves → t.score ≤ u.score) : t.OrderedBroom := by
  cases t with
  | leaf w => trivial
  | branch k a b f =>
    let t := branch k a b f
    have nt : 0 < t.num := branch_num_pos ..
    have dt : 0 < t.den := branch_den_pos ..
    apply ordered_of_linear_min (r:=t.score) (div_pos nt dt)
    rintro ⟨u,hu⟩
    have hs := hmin u hu.2.1
    change t.score ≤ u.score at hs
    have ub : t.score*u.den ≤ u.num := by
      rcases u.den_nonneg.eq_or_lt with he | hp
      · rw [←he,mul_zero]; exact u.num_nonneg
      · exact (le_div_iff₀ hp).mp hs
    have z : cost t.score t = 0 := by unfold cost score; field_simp
    have hc := hu.2.2
    rw [z] at hc
    change u.num-t.score*u.den < 0 at hc
    linarith

private def allBranches (s : Finset Tree) (k : ℕ) : Finset Tree := by
  classical
  exact Finset.univ.image (fun v : s × s × (Fin k → s) =>
    branch k v.1.val v.2.1.val (fun j => (v.2.2 j).val))

private def bounded (tips : Finset Tree) (K : ℕ) : ℕ → Finset Tree
  | 0 => tips
  | d+1 => by
    classical
    exact tips ∪ (Finset.range (K+1)).biUnion (allBranches (bounded tips K d))

private theorem card_branch (k : ℕ) (a b : Tree) (f : Fin k → Tree) :
    (branch k a b f).leaves.card = a.leaves.card+b.leaves.card+∑ i, (f i).leaves.card := by
  simp [leaves,Multiset.card_sum]

private theorem card_pos (t : Tree) : 0 < t.leaves.card := by
  induction t with
  | leaf => simp [leaves]
  | branch k a b f ia ib _ => rw [card_branch]; omega

private theorem in_bounded (tips : Finset Tree) (K d : ℕ) (t : Tree) (hd : t.leaves.card ≤ d)
    (hK : d≤K) (hs : ∀ w : Weight, w.val ∈ t.leaves → leaf w ∈ tips) : t ∈ bounded tips K d := by
  classical
  induction d generalizing t with
  | zero => exact (by have := card_pos t; omega : False).elim
  | succ d ih =>
    rw [bounded, Finset.mem_union]
    cases t with
    | leaf w => exact Or.inl (hs w (by simp [leaves]))
    | branch k a b f =>
      right
      rw [card_branch] at hd
      have ha := card_pos a
      have hb := card_pos b
      have H (i : Fin k) : (f i).leaves.card ≤ ∑ j, (f j).leaves.card :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (f j).leaves.card) (Finset.mem_univ i)
      have hk : k ≤ ∑ j, (f j).leaves.card := by
        calc
          k = ∑ _ : Fin k, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun j _ => card_pos (f j)
      have A := ih a (by omega) (by omega) (fun w hw => hs w (by simp [leaves,Multiset.mem_add,hw]))
      have B := ih b (by omega) (by omega) (fun w hw => hs w (by simp [leaves,Multiset.mem_add,hw]))
      have F (i : Fin k) := ih (f i) (by have := H i; omega) (by omega)
        (fun w hw => hs w (by
          have hle := Finset.single_le_sum (fun j _ => Multiset.zero_le ((f j).leaves)) (Finset.mem_univ i)
          have hmem : w.val ∈ ∑ j, (f j).leaves := Multiset.mem_of_le hle hw
          simp [leaves,Multiset.mem_add,hmem]))
      apply Finset.mem_biUnion.mpr
      refine ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
      apply Finset.mem_image.mpr
      exact ⟨(⟨a,A⟩,⟨b,B⟩,fun i => ⟨f i,F i⟩), Finset.mem_univ _, rfl⟩

/-- The feasible class at given leaf masses is finite even though positive real
weights and vertex arities have no a priori common bound. -/
theorem finite_fiber (t : Tree) : {u : Tree | u.leaves = t.leaves}.Finite := by
  classical
  let tips := t.leaves.toFinset.biUnion fun x => if h : 0 < x then {leaf ⟨x,h⟩} else ∅
  let S := bounded tips t.leaves.card t.leaves.card
  apply S.finite_toSet.subset
  intro u hu
  change u.leaves=t.leaves at hu
  apply in_bounded tips _ _ _ (by rw [hu]) le_rfl
  intro w hw
  dsimp only [tips]
  apply Finset.mem_biUnion.mpr
  exact ⟨w.val,Multiset.mem_toFinset.mpr (hu ▸ hw),by simp [w.property]⟩

/-- Every leaf multiset realized by a tree has a minimizing ordered broom. -/
theorem exists_ordered_minimum (t : Tree) :
    ∃ b : Tree, b.leaves=t.leaves ∧ b.OrderedBroom ∧
      ∀ u : Tree, u.leaves=t.leaves → b.score ≤ u.score := by
  classical
  let s := (finite_fiber t).toFinset
  have mem (u : Tree) : u ∈ s ↔ u.leaves=t.leaves := by simp [s]
  obtain ⟨b,hb,hm⟩ := s.exists_min_image score ⟨t,(mem t).mpr rfl⟩
  have be := (mem b).mp hb
  have win (u : Tree) (he : u.leaves=t.leaves) := hm u ((mem u).mpr he)
  exact ⟨b,be,every_minimum_is_ordered_broom b (fun u he => win u (he.trans be)),win⟩

/-- All ties are retained: a candidate attains the global minimum exactly when
it is an ordered broom and no ordered broom with the same masses beats it. -/
theorem minimum_iff_ordered_competitors (t : Tree) :
    (∀ u : Tree, u.leaves=t.leaves → t.score≤u.score) ↔
    t.OrderedBroom ∧ ∀ b : Tree, b.leaves=t.leaves → b.OrderedBroom → t.score≤b.score := by
  constructor
  · intro hm
    exact ⟨every_minimum_is_ordered_broom t hm,fun b he _ => hm b he⟩
  · rintro ⟨_,h⟩ u he
    obtain ⟨b,hb,ho,hm⟩ := exists_ordered_minimum t
    exact (h b hb ho).trans (hm u he)

end ExtensionExtrema.Exchange.Tree
