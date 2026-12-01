import ExtensionMatching
import Mathlib.NumberTheory.Bertrand

/-! Lifting an arbitrary tree with the same scalar inventory to the tagged
N3DM proof. Multiplicities are retained in all maps. -/
namespace Research.Matching
open ExtensionExtrema CloneTree Finset
open TaggedTree
noncomputable section
open Classical

def Tag.val : Tag → ℕ
  | .X u | .Y u | .L u | .P u => u

def Tag.code (K b : ℕ) (t : Tag) : ℕ :=
  encode b (digit K 0 t) (digit K 1 t) (digit K 2 t) (digit K 3 t)

private theorem code_inj {K b : ℕ} (hb : 4*K+4 < b) {s t : Tag}
    (hs : s.val < K) (ht : t.val < K) (he : s.code K b = t.code K b) : s = t := by
  have bound (u : Tag) (hu : u.val < K) : digit K 0 u < b ∧ digit K 1 u < b ∧ digit K 2 u < b := by
    cases u <;> simp [Tag.val, digit] at * <;> omega
  obtain ⟨s₀,s₁,s₂⟩ := bound s hs
  obtain ⟨t₀,t₁,t₂⟩ := bound t ht
  obtain ⟨e₀,e₁,e₂,e₃⟩ := (compare_coordinates s₀ s₁ s₂ t₀ t₁ t₂).mp he
  cases s <;> cases t <;> simp_all [Tag.val, digit]
  omega

private def readTag (K b : ℕ) (w : ℝ) : Tag :=
  if H : ∃ t : Tag, t.val < K ∧ (t.code K b : ℝ) = w then H.choose else .X 0

private theorem read_code {K b : ℕ} (hb : 4*K+4 < b) (t : Tag) (ht : t.val < K) :
    readTag K b (t.code K b) = t := by
  have H : ∃ s : Tag, s.val < K ∧ (s.code K b : ℝ) = t.code K b := ⟨t,ht,rfl⟩
  rw [readTag,dif_pos H]
  apply code_inj hb H.choose_spec.1 ht
  exact_mod_cast H.choose_spec.2

private def tagTree (K b : ℕ) : CloneTree → TaggedTree
  | .node w n c => .node (readTag K b w) n (fun i => tagTree K b (c i))

private def mapBag (f : α → β) : Multiset α →+ Multiset β where
  toFun s := s.map f
  map_zero' := rfl
  map_add' := Multiset.map_add _

private theorem tagTree_inventory (K b : ℕ) (t : CloneTree) :
    (tagTree K b t).tags = mapBag (readTag K b) (inventory t) := by
  induction t with
  | node w n c ih =>
    simp only [tagTree, tags, inventory, map_add, map_sum, ih]
    rfl

private theorem tagTree_inverse {K b : ℕ} (hb : 4*K+4 < b) (t : CloneTree)
    (H : ∀ w ∈ inventory t, ∃ s : Tag, s.val < K ∧ (s.code K b : ℝ) = w) :
    (tagTree K b t).realized K b = t := by
  induction t with
  | node w n c ih =>
    obtain ⟨s,hs,he⟩ := H w (by simp [inventory])
    have hc (i : Fin n) : (tagTree K b (c i)).realized K b = c i :=
      ih i (fun a ha => H a (by
        simp only [inventory, Multiset.mem_add, Finset.mem_sum, mem_univ, true_and]
        exact Or.inr ⟨i,ha⟩))
    simp only [tagTree, realized, hc]
    rw [← he, read_code hb s hs]
    rfl

def inputTags {m : ℕ} (x y z : Fin m → ℕ) : Multiset Tag :=
  ∑ i, ({Tag.X (x i)} + {Tag.P (x i)} + {Tag.Y (y i)} + {Tag.L (z i)} + {Tag.L (z i)})

private theorem inputTags_valid {m K : ℕ} {x y z : Fin m → ℕ}
    (hx : ∀ i, x i < K) (hy : ∀ i, y i < K) (hz : ∀ i, z i < K) :
    ∀ t ∈ inputTags x y z, t.val < K := by
  intro t ht
  simp only [inputTags, Finset.mem_sum, mem_univ, true_and, Multiset.mem_add,
    Multiset.mem_singleton] at ht
  obtain ⟨i,h⟩ := ht
  rcases h with (((rfl|rfl)|rfl)|rfl)|rfl <;> simp_all [Tag.val]

/-- Lift any scalar forest with the encoded inventory to a tagged forest of
the *same shapes*, branch by branch, with exactly the required tags. -/
theorem lift_forest {K b d : ℕ} (hb : 4*K+4 < b) (c : Fin d → CloneTree) (M : Multiset Tag)
    (valid : ∀ t ∈ M, t.val < K)
    (hinv : (∑ i, inventory (c i)) = M.map (fun t => (t.code K b : ℝ))) :
    ∃ g : Fin d → TaggedTree, (∀ i, (g i).realized K b = c i) ∧ ∑ i, (g i).tags = M := by
  refine ⟨fun i => tagTree K b (c i), ?_, ?_⟩
  · intro i
    apply tagTree_inverse hb
    intro w hw
    have hall : w ∈ ∑ j, inventory (c j) := (Finset.mem_sum _ _).2 ⟨i,mem_univ _,hw⟩
    rw [hinv, Multiset.mem_map] at hall
    obtain ⟨t,ht,he⟩ := hall
    exact ⟨t, valid t ht, he⟩
  · simp only [tagTree_inventory]
    rw [← map_sum, hinv]
    change (M.map _).map _ = M
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id M]
    exact Multiset.map_congr rfl (fun t ht => read_code hb t (valid t ht))

private theorem codeX (K b u : ℕ) : (Tag.X u).code K b = weightX b u := by simp [Tag.code,digit,encode,weightX,add_comm]
private theorem codeY (K b u : ℕ) : (Tag.Y u).code K b = weightY b u := by simp [Tag.code,digit,encode,weightY]; ring
private theorem codeL (K b u : ℕ) : (Tag.L u).code K b = weightL b u := by simp [Tag.code,digit,encode,weightL]; ring
private theorem codeP (K b u : ℕ) : (Tag.P u).code K b = weightP b K u := by simp [Tag.code,digit,encode,weightP]; ring

private theorem scalar_inventory {m : ℕ} (x y z : Fin m → ℕ) (K : ℕ) :
    inventory (assignedTree x y z K 1 1) =
      {((rootWeight (base m K) K x y z : ℕ) : ℝ)} +
        mapBag (fun t => (t.code K (base m K) : ℝ)) (inputTags x y z) := by
  simp only [assignedTree,inventory,gadget,fork,leaf,Fin.sum_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one, univ_eq_empty, sum_empty, add_zero, Equiv.Perm.one_apply,
    inputTags, map_sum, map_add, mapBag, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Multiset.map_singleton,codeX,codeY,codeL,codeP,add_assoc]


private def evalBag {β : Type*} [AddCommMonoid β] (f : α → β) : Multiset α →+ β where
  toFun s := (s.map f).sum
  map_zero' := by simp
  map_add' := by simp

@[simp] private theorem eval_one {β : Type*} [AddCommMonoid β] (f : α → β) (a : α) :
    evalBag f {a} = f a := by simp [evalBag]

private theorem total_tags (f : Tag → ℕ) (t : TaggedTree) : t.total f = evalBag f t.tags := by
  induction t with
  | node tag n c ih => simp only [total,tags,map_add,map_sum,eval_one,ih]

private structure Row where
  used : Bool
  y : ℕ
  z : ℕ

private def Row.pieces (x : ℕ) (r : Row) : Multiset Tag :=
  if r.used then {Tag.Y r.y} + {Tag.L r.z} + {Tag.L r.z} else {Tag.P x}

private theorem read_slot {K x : ℕ} {t : TaggedTree} (H : Slot K x t) :
    ∃ r : Row, t.tags = r.pieces x ∧ (r.used = true → x+r.y+r.z=K) := by
  rcases H with h | ⟨y,z,h,hs⟩
  · exact ⟨⟨false,0,0⟩,h,by simp⟩
  · exact ⟨⟨true,y,z⟩,h,fun _ => hs⟩

private theorem read_branch {K : ℕ} (t : TaggedTree) (H : match t with
    | .node tag n c => ∃ x, tag = Tag.X x ∧ n = 2 ∧ ∀ i, Slot K x (c i)) :
    ∃ (x : ℕ) (rows : Fin 2 → Row), t.tags = {Tag.X x} + ∑ j, (rows j).pieces x ∧
      ∀ j, (rows j).used = true → x + (rows j).y + (rows j).z = K := by
  cases t with
  | node tag n c =>
    obtain ⟨x,rfl,rfl,H⟩ := H
    choose r he hv using fun i => read_slot (H i)
    exact ⟨x,r,by simp [tags,he],hv⟩

private def linearProbe (X Y Z : ℕ → ℤ) : Tag → ℤ
  | .X x => 2*X x
  | .P x => -X x
  | .Y y => Y y
  | .L z => Z z

private theorem row_balance (X Y Z : ℕ → ℤ) (x : ℕ) (r : Row) :
    X x + evalBag (linearProbe X Y Z) (r.pieces x) =
      if r.used then X x + Y r.y + 2*Z r.z else 0 := by
  rcases r with ⟨b,y,z⟩
  cases b <;> simp only [Row.pieces,Bool.false_eq_true,Bool.not_eq_true,if_false,if_true,
    map_add,eval_one,linearProbe] <;> ring

private theorem source_probe {m : ℕ} (X Y Z : ℕ → ℤ) (x y z : Fin m → ℕ) :
    evalBag (linearProbe X Y Z) (inputTags x y z) =
      ∑ i, (X (x i) + Y (y i) + 2*Z (z i)) := by
  simp only [inputTags,map_sum,map_add,eval_one,linearProbe]
  exact sum_congr rfl fun i _ => by ring

private def tick (v u : ℕ) : ℤ := if u = v then 1 else 0

private theorem count_by_sum {α : Type*} [Fintype α] (a : α → ℕ) (v : ℕ) :
    (∑ i, tick v (a i)) = (Fintype.card {i // a i = v} : ℤ) := by
  simp [tick,Fintype.card_subtype,Finset.sum_boole]

private theorem equate_occurrences {α β : Type*} [Fintype α] [Fintype β]
    (a : α → ℕ) (b : β → ℕ) (h : ∀ v, (∑ i, tick v (a i)) = ∑ j, tick v (b j)) :
    ∃ e : α ≃ β, ∀ i, b (e i) = a i := by
  have H (v) : Fintype.card {i // a i = v} = Fintype.card {j // b j = v} := by
    have E := h v
    rw [count_by_sum, count_by_sum] at E
    exact_mod_cast E
  let e (v : ℕ) : {i // a i = v} ≃ {j // b j = v} := Fintype.equivOfCardEq (H v)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

/-- Account for every input occurrence in an arbitrary decoded forest. The
test functions separately identify each multiplicity in X, Y and Z. -/
theorem recover_forest {d m K : ℕ} (g : Fin d → TaggedTree) (x y z : Fin m → ℕ)
    (hinv : ∑ i, (g i).tags = inputTags x y z)
    (hshape : ∀ i, match g i with
      | .node tag n c => ∃ u, tag = Tag.X u ∧ n=2 ∧ ∀ j, Slot K u (c j)) :
    Solvable x y z K := by
  choose a r hs hv using fun i => read_branch (g i) (hshape i)
  let I := {p : Fin d × Fin 2 // (r p.1 p.2).used = true}
  let A (p : I) := a p.1.1
  let B (p : I) := (r p.1.1 p.1.2).y
  let C (p : I) := (r p.1.1 p.1.2).z
  have probe (X Y Z : ℕ → ℤ) :
      (∑ i, (X (x i) + Y (y i) + 2*Z (z i))) =
      ∑ p : I, (X (A p) + Y (B p) + 2*Z (C p)) := by
    rw [← source_probe, ← hinv, map_sum]
    have rowSum (i : Fin d) :
        evalBag (linearProbe X Y Z) (g i).tags =
        ∑ j, if (r i j).used then X (a i) + Y (r i j).y + 2*Z (r i j).z else 0 := by
      rw [hs, map_add, eval_one, map_sum]
      simp only [linearProbe, Fin.sum_univ_two]
      linarith only [row_balance X Y Z (a i) (r i 0), row_balance X Y Z (a i) (r i 1)]
    simp_rw [rowSum]
    rw [← Fintype.sum_prod_type']
    let F (p : Fin d × Fin 2) := X (a p.1) + Y (r p.1 p.2).y + 2*Z (r p.1 p.2).z
    change (∑ p, if (r p.1 p.2).used then F p else 0) = ∑ i : I, F i.val
    have he : (univ : Finset I) = univ.subtype (fun p : Fin d × Fin 2 => (r p.1 p.2).used = true) := by
      ext; simp
    rw [he,Finset.sum_subtype_eq_sum_filter, Finset.sum_filter]
  obtain ⟨ex,hx⟩ := equate_occurrences x A (fun v => by simpa using probe (tick v) 0 0)
  obtain ⟨ey,hy⟩ := equate_occurrences y B (fun v => by simpa using probe 0 (tick v) 0)
  obtain ⟨ez,hz⟩ := equate_occurrences z C (fun v => by
    have H := probe 0 0 (tick v)
    simp only [Pi.zero_apply,zero_add, ← mul_sum] at H
    omega)
  refine ⟨ex.trans ey.symm, ex.trans ez.symm, fun i => ?_⟩
  have H := hv (ex i).1.1 (ex i).1.2 (ex i).2
  change A (ex i) + B (ex i) + C (ex i) = K at H
  simpa [Equiv.trans_apply, ←hx, ←hy, ←hz] using H

private theorem occupied_from_inventory (t : CloneTree) (H : ∀ u ∈ inventory t, 1 ≤ u) : occupied t := by
  induction t with
  | node w n c ih =>
    refine ⟨H w (by simp [inventory]), fun i => ih i (fun u hu => H u ?_)⟩
    simp only [inventory,Multiset.mem_add,Finset.mem_sum,mem_univ,true_and]
    exact Or.inr ⟨i,hu⟩

private theorem actual_mass (t : CloneTree) : t.mass = evalBag id (inventory t) := by
  induction t with
  | node w n c ih => simp only [inventory,mass,map_add,map_sum,eval_one,ih,id_eq]

private theorem canonical_dominant {m : ℕ} (x y z : Fin m → ℕ) (K : ℕ) :
    (assignedTree x y z K 1 1).mass < 2*(rootWeight (base m K) K x y z : ℝ) := by
  simp only [assignedTree,mass,gadget,fork,leaf, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one,univ_eq_empty,sum_empty,add_zero,Equiv.Perm.one_apply,rootWeight,
    Nat.cast_add,Nat.cast_one,Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat]
  have h (a b c d : ℝ) : a+(b+(c+(d+d))) = a+b+c+2*d := by ring
  simp_rw [h]
  linarith

private theorem encoded_positive {K b : ℕ} (hb : 0 < b) (t : Tag) : 0 < t.code K b := by
  cases t <;> simp only [codeX,codeY,codeL,codeP,weightX,weightY,weightL,weightP] <;> positivity

private theorem source_digits {m K : ℕ} (x y z : Fin m → ℕ) (hx : ∀ i, x i < K)
    (ht : ∑ i, (x i + y i + z i) = m*K) :
    let M := inputTags x y z
    evalBag (digit K 0) M = 4*m*K ∧ evalBag (digit K 1) M = m ∧
      evalBag (digit K 2) M = 2*m ∧ evalBag (digit K 3) M = 4*m := by
  dsimp only
  have h₀ : evalBag (digit K 0) (inputTags x y z) = 4*m*K := by
    simp only [inputTags,map_sum,map_add,eval_one]
    calc
      _ = ∑ i, (2*(x i + y i + z i) + 2*K) := by
        apply sum_congr rfl
        intro i _
        simp [digit]
        have := hx i
        omega
      _ = 4*m*K := by simp [sum_add_distrib, ← mul_sum,ht]; ring
  refine ⟨h₀,?_,?_,?_⟩ <;> simp only [inputTags,map_sum,map_add,eval_one] <;>
    simp [digit,mul_comm]

/-- The unrestricted height-three reduction on the promised prime-size
N3DM inputs: *every* tree using the scalar input multiset is admissible.
No tag, original role, arity or topology is supplied to the decision problem. -/
theorem free_tree_reduction {m K : ℕ} (hm : m.Prime) (x y z : Fin m → ℕ)
    (hx : ∀ i, x i < K) (hy : ∀ i, y i < K) (hz : ∀ i, z i < K)
    (ht : ∑ i, (x i + y i + z i) = m*K) :
    (∃ t : CloneTree, inventory t = inventory (assignedTree x y z K 1 1) ∧ t.score = 1) ↔
      Solvable x y z K := by
  let b := base m K
  have hm₂ := hm.two_le
  have hb : 4*K+4 < b := by dsimp [b,base]; nlinarith
  have hb₀ : 0 < b := by omega
  have valid := inputTags_valid hx hy hz
  have hroot : 0 < rootWeight b K x y z := by unfold rootWeight; omega
  constructor
  · rintro ⟨t,hi,hscore⟩
    have inv := hi.trans (scalar_inventory x y z K)
    have Hocc : occupied t := occupied_from_inventory t (fun u hu => by
      rw [inv] at hu
      rcases Multiset.mem_add.mp hu with hr | h
      · rw [Multiset.mem_singleton.mp hr]
        exact_mod_cast hroot
      · obtain ⟨tag,_,rfl⟩ := Multiset.mem_map.mp h
        exact_mod_cast encoded_positive hb₀ tag)
    have hbig : t.mass < 2*(rootWeight b K x y z : ℝ) := by
      rw [actual_mass,hi,←actual_mass]
      exact canonical_dominant x y z K
    cases t with
    | node w d c =>
      have hn : d ≠ 0 := by
        rintro rfl
        simp [score,den] at hscore
      have hp := (full_score_iff (Nat.pos_of_ne_zero hn) Hocc).mp hscore
      have wr := dominant_root Hocc hp
        (v:=(rootWeight b K x y z : ℝ)) (by rw [inv]; simp [b]) hbig
      subst w
      have forestInv : (∑ i, inventory (c i)) = (inputTags x y z).map (fun t => (t.code K b : ℝ)) :=
        add_left_cancel inv
      obtain ⟨g, hg, htags⟩ := lift_forest hb c _ valid forestInv
      obtain ⟨h₀,h₁,h₂,h₃⟩ := source_digits x y z hx ht
      have totals (k : Fin 4) :
          (∑ i, (g i).total (digit K k)) = evalBag (digit K k) (inputTags x y z) := by
        simp only [total_tags,←map_sum,htags]
      have hbound (k : Fin 4) : (∑ i, (g i).total (digit K k)) < b := by
        rw [totals]
        fin_cases k
        · exact lt_of_eq_of_lt h₀ (by dsimp [b,base]; omega)
        · exact lt_of_eq_of_lt h₁ (by dsimp [b,base]; omega)
        · exact lt_of_eq_of_lt h₂ (by dsimp [b,base]; omega)
        · exact lt_of_eq_of_lt h₃ (by dsimp [b,base]; omega)
      obtain ⟨_,shape⟩ := decode_root_forest hm (show 2 ≤ d by have := hp.1; omega) g
        (fun i j => by rw [hg,hg]; exact hp.2.1 i j)
        (fun i => by rw [hg]; exact hp.2.2 i) hbound
        ((totals 0).trans h₀) ((totals 1).trans h₁) ((totals 2).trans h₂) ((totals 3).trans h₃)
        (fun u i h => valid (.X u) (by
          rw [← htags]
          exact (Finset.mem_sum _ _).2 ⟨i,mem_univ i,h⟩))
      exact recover_forest g x y z htags shape
  · rintro ⟨σ,τ,H⟩
    exact ⟨_, assigned_inventory x y z K σ τ,
      (assigned_full_iff hm₂ x y z (fun i => (hx i).le) σ τ).2 H⟩

/-- Height measured in edges; a leaf already has height zero. -/
def heightAtMost : ℕ → CloneTree → Prop
  | 0, .node _ n _ => n = 0
  | h+1, .node _ _ c => ∀ i, heightAtMost h (c i)

private theorem witness_height {m K : ℕ} (x y z : Fin m → ℕ) (σ τ : Equiv.Perm (Fin m)) :
    heightAtMost 3 (assignedTree x y z K σ τ) := by
  simp [assignedTree,gadget,fork,leaf,heightAtMost,Fin.forall_fin_two]

private theorem solvable_reindex {α β : Type*} (e : α ≃ β) (x y z : α → ℕ) (K : ℕ) :
    Solvable (x ∘ e.symm) (y ∘ e.symm) (z ∘ e.symm) K ↔ Solvable x y z K := by
  constructor
  · rintro ⟨σ,τ,H⟩
    exact ⟨(e.trans σ).trans e.symm,(e.trans τ).trans e.symm,
      fun i => by simpa using H (e i)⟩
  · rintro ⟨σ,τ,H⟩
    exact ⟨(e.symm.trans σ).trans e,(e.symm.trans τ).trans e,
      fun i => by simpa using H (e.symm i)⟩

def reindexedPad {n d : ℕ} (a : Fin n → ℕ) (dummy : ℕ) : Fin (n+d) → ℕ :=
  padded a dummy ∘ finSumFinEquiv.symm

/-- The scalar inventory computed only from the original N3DM lists and the
number of dummy triples. No solution or permutation enters the reduction. -/
def reducedInventory {n : ℕ} (d B : ℕ) (x y z : Fin n → ℕ) : Multiset ℝ :=
  inventory (assignedTree (reindexedPad (d:=d) x 1)
    (reindexedPad y 2) (reindexedPad z (10*B-3)) (10*B) 1 1)

private theorem reduction_at_padding {n d B : ℕ} (hp : (n+d).Prime) (hB : 0 < B)
    (x y z : Fin n → ℕ) (hx : ∀ i, x i < B) (hy : ∀ i, y i < B) (hz : ∀ i, z i < B)
    (ht : ∑ i, (x i+y i+z i) = n*B) :
    ((∃ t, inventory t = reducedInventory d B x y z ∧ t.score = 1) ↔ Solvable x y z B) ∧
    ((∃ t, heightAtMost 3 t ∧ inventory t = reducedInventory d B x y z ∧ t.score = 1) ↔
      Solvable x y z B) := by
  let X := reindexedPad (d:=d) x 1
  let Y := reindexedPad (d:=d) y 2
  let Z := reindexedPad (d:=d) z (10*B-3)
  let e := @finSumFinEquiv n d
  have bound (a : Fin n → ℕ) (ha : ∀ i, a i < B) (w : ℕ) (hw : w < 10*B) (i : Fin (n+d)) :
      reindexedPad a w i < 10*B := by
    unfold reindexedPad Function.comp
    cases finSumFinEquiv.symm i with
    | inl j => change 10*a j < 10*B; have := ha j; omega
    | inr j => exact hw
  have hX := bound x hx 1 (by omega)
  have hY := bound y hy 2 (by omega)
  have hZ := bound z hz (10*B-3) (by omega)
  have total : (∑ i, (X i+Y i+Z i)) = (n+d)*(10*B) := by
    let f (i : Fin n ⊕ Fin d) := padded x 1 i + padded y 2 i + padded z (10*B-3) i
    change (∑ i, f (finSumFinEquiv.symm i)) = _
    rw [Equiv.sum_comp, Fintype.sum_sum_type]
    have h₁ (i : Fin n) : f (.inl i) = 10*(x i+y i+z i) := by simp [f,padded]; ring
    have h₂ (i : Fin d) : f (.inr i) = 10*B := by simp [f,padded]; omega
    simp only [h₁,h₂, ← mul_sum,ht,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
    ring
  have src : Solvable X Y Z (10*B) ↔ Solvable x y z B :=
    (solvable_reindex e _ _ _ _).trans (padding_iff hB x y z)
  have main := (free_tree_reduction hp X Y Z hX hY hZ total).trans src
  refine ⟨main, fun ⟨t,_,hi,hs⟩ => main.mp ⟨t,hi,hs⟩, ?_⟩
  intro H
  obtain ⟨σ,τ,he⟩ := src.mpr H
  exact ⟨assignedTree X Y Z (10*B) σ τ, witness_height X Y Z σ τ, assigned_inventory X Y Z _ σ τ,
    (assigned_full_iff hp.two_le X Y Z (fun i => (hX i).le) σ τ).2 he⟩

/-- The unrestricted reduction for every positive input length and target
on the numerical promise. A prime padded size within 2n works both with
and without the height-three constraint. -/
theorem numerical_matching_reduction {n B : ℕ} (hn : 0 < n) (hB : 0 < B)
    (x y z : Fin n → ℕ) (hx : ∀ i, x i < B) (hy : ∀ i, y i < B) (hz : ∀ i, z i < B)
    (ht : ∑ i, (x i+y i+z i) = n*B) :
    ∃ d, (n+d).Prime ∧ n+d ≤ 2*n ∧
      ((∃ t, inventory t = reducedInventory d B x y z ∧ t.score = 1) ↔ Solvable x y z B) ∧
      ((∃ t, heightAtMost 3 t ∧ inventory t = reducedInventory d B x y z ∧ t.score = 1) ↔
        Solvable x y z B) := by
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul n hn.ne'
  have he : n+(p-n) = p := by omega
  exact ⟨p-n,he.symm ▸ hp,by omega,
    reduction_at_padding (he.symm ▸ hp) hB x y z hx hy hz ht⟩

/-- Linear output length and an explicit polynomial upper bound on every
positive encoded integer, including the special root. The base is
1+4mK+4m. Bounds apply before or after reindexing and padding. -/
theorem scalar_size {m K : ℕ} (hm : 0 < m) (x y z : Fin m → ℕ)
    (hx : ∀ i, x i < K) (hy : ∀ i, y i < K) (hz : ∀ i, z i < K) :
    let M := inventory (assignedTree x y z K 1 1)
    let b := base m K
    M.card = 5*m+1 ∧ ∀ w ∈ M, ∃ u : ℕ, w = u ∧ 0 < u ∧
      u ≤ 1+m*(b + 2*b^2 + 4*b^3 + 10*K) := by
  dsimp only
  rw [scalar_inventory]
  let b := base m K
  let bound := b + 2*b^2 + 4*b^3 + 10*K
  have hb : 0 < b := by dsimp [b,base]; omega
  have hR : rootWeight b K x y z ≤ 1 + m*bound := by
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ _ : Fin m, bound := by
        apply sum_le_sum
        intro i _
        dsimp [bound,weightX,weightY,weightP,weightL]
        have := hx i
        have := hy i
        have := hz i
        omega
      _ = _ := by simp
  refine ⟨?_,?_⟩
  · simp [mapBag,inputTags, Multiset.card_sum]
    omega
  · intro w hw
    rcases Multiset.mem_add.mp hw with h | h
    · exact ⟨rootWeight b K x y z,Multiset.mem_singleton.mp h,by unfold rootWeight; omega,hR⟩
    · obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp h
      have hv := inputTags_valid hx hy hz t ht
      have htb : t.code K b ≤ bound := by
        cases t <;> simp only [Tag.val] at hv <;>
          simp only [codeX,codeY,codeL,codeP,weightX,weightY,weightL,weightP,bound] <;> omega
      refine ⟨t.code K b,rfl,encoded_positive hb t,htb.trans ?_⟩
      change bound ≤ 1 + m*bound
      have := Nat.mul_le_mul_right bound (show 1 ≤ m by omega)
      omega

private def Admissible {n : ℕ} (x y z : Fin n → ℕ) (B : ℕ) :=
  (∀ i, x i < B) ∧ (∀ i, y i < B) ∧ (∀ i, z i < B) ∧ ∑ i, (x i+y i+z i) = n*B

private theorem admissible_of_solution {n B : ℕ} {x y z : Fin n → ℕ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hz : ∀ i, 0 < z i)
    (H : Solvable x y z B) : Admissible x y z B := by
  obtain ⟨σ,τ,h⟩ := H
  refine ⟨fun i => by have := h i; have := hz (τ i); omega, ?_, ?_, ?_⟩
  · intro i
    have he := h (σ.symm i)
    rw [Equiv.apply_symm_apply] at he
    have := hx (σ.symm i)
    omega
  · intro i
    have he := h (τ.symm i)
    rw [Equiv.apply_symm_apply] at he
    have := hy (σ (τ.symm i))
    omega
  · have he : (∑ i, (x i+y (σ i)+z (τ i))) = ∑ _ : Fin n, B := sum_congr rfl (fun i _ => h i)
    simpa [sum_add_distrib, Equiv.sum_comp] using he

private theorem inventory_nonempty (t : CloneTree) : 1 ≤ (inventory t).card := by
  cases t with
  | node w n c => simp [inventory]

private theorem two_weights_no (t : CloneTree) (hi : inventory t = ({1}+{1} : Multiset ℝ)) :
    t.score ≠ 1 := by
  have ho := occupied_from_inventory t (fun w hw => by
    rw [hi] at hw
    exact (show w = 1 by simpa using hw).ge)
  intro hs
  cases t with
  | node w n c =>
    have hn : n ≠ 0 := by rintro rfl; simp [score,den] at hs
    have hp := (full_score_iff (Nat.pos_of_ne_zero hn) ho).mp hs
    have hdeg := hp.1
    have hcard := congrArg Multiset.card hi
    simp only [inventory,Multiset.card_add,Multiset.card_singleton,Multiset.card_sum] at hcard
    have hc : (∑ _ : Fin n, (1:ℕ)) ≤ ∑ i, (inventory (c i)).card :=
      sum_le_sum (fun i _ => inventory_nonempty (c i))
    simp at hc
    omega

/-- Invalid positive-integer N3DM inputs are mapped to a fixed two-node NO
instance. The admissibility checks examine only the given lists and target. -/
def checkedInventory {n : ℕ} (d B : ℕ) (x y z : Fin n → ℕ) : Multiset ℝ :=
  if Admissible x y z B then reducedInventory d B x y z else {1}+{1}

/-- All positive input lists, including those that fail the numerical checks. -/
theorem all_positive_matching_reduction {n B : ℕ} (hn : 0 < n) (hB : 0 < B)
    (x y z : Fin n → ℕ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hz : ∀ i, 0 < z i) :
    ∃ d, (n+d).Prime ∧ n+d ≤ 2*n ∧
      ((∃ t, inventory t = checkedInventory d B x y z ∧ t.score = 1) ↔ Solvable x y z B) ∧
      ((∃ t, heightAtMost 3 t ∧ inventory t = checkedInventory d B x y z ∧ t.score = 1) ↔
        Solvable x y z B) := by
  by_cases h : Admissible x y z B
  · obtain ⟨d,hp,hd,H⟩ := numerical_matching_reduction hn hB x y z h.1 h.2.1 h.2.2.1 h.2.2.2
    exact ⟨d,hp,hd,by simpa [checkedInventory,h] using H⟩
  · obtain ⟨p,hp,hl,hr⟩ := Nat.exists_prime_lt_and_le_two_mul n hn.ne'
    have he : n+(p-n) = p := by omega
    have hno := mt (admissible_of_solution hx hy hz) h
    refine ⟨p-n,he.symm ▸ hp,by omega, ?_, ?_⟩
    · simpa [checkedInventory,h,hno] using
        (show ¬∃ t, inventory t = ({1}+{1} : Multiset ℝ) ∧ t.score = 1 from
          fun ⟨t,hi,hs⟩ => (two_weights_no t hi) hs)
    · simpa [checkedInventory,h,hno] using
        (show ¬∃ t, heightAtMost 3 t ∧ inventory t = ({1}+{1} : Multiset ℝ) ∧ t.score = 1 from
          fun ⟨t,_,hi,hs⟩ => (two_weights_no t hi) hs)

end
end Research.Matching
