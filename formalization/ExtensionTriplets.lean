import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! E03/E04, positive rooted triples with required and forbidden clades.
The two child orientations are both represented; membership and extrema
are insensitive to this choice. -/
namespace RootedTriplets

inductive Tree (α : Type*) where
  | leaf (x : α)
  | fork (L R : Tree α)
  deriving DecidableEq

structure Triple (α : Type*) where
  a : α
  b : α
  c : α
  deriving DecidableEq

structure Evidence (α : Type*) where
  triples : Finset (Triple α)
  required : Finset (Finset α)
  forbidden : Finset (Finset α)

variable {α : Type*} [DecidableEq α]

def labels : Tree α → Finset α
  | .leaf x => {x}
  | .fork l r => labels l ∪ labels r

def distinct : Tree α → Prop
  | .leaf _ => True
  | .fork l r => Disjoint (labels l) (labels r) ∧ distinct l ∧ distinct r

theorem labels_nonempty (t : Tree α) : (labels t).Nonempty := by
  induction t with
  | leaf x => exact ⟨x,by simp [labels]⟩
  | fork l _ hl _ => exact hl.mono Finset.subset_union_left

/-- A clade is the whole descendant label set of an actual vertex. -/
def clades : Tree α → Finset (Finset α)
  | .leaf x => {{x}}
  | .fork l r => insert (labels l ∪ labels r) (clades l ∪ clades r)

theorem root_clade (t : Tree α) : labels t ∈ clades t := by cases t <;> simp [labels, clades]

theorem clade_subset {t : Tree α} {c : Finset α} (h : c ∈ clades t) : c ⊆ labels t := by
  induction t with
  | leaf x =>
    have hh : c = {x} := Finset.mem_singleton.mp h
    simp [labels,hh]
  | fork l r hl hr =>
    simp only [clades, Finset.mem_insert, Finset.mem_union] at h
    rcases h with h|h|h
    · simp [labels,h]
    · exact (hl h).trans Finset.subset_union_left
    · exact (hr h).trans Finset.subset_union_right

def active (q : Triple α) (s : Finset α) := q.a ∈ s ∧ q.b ∈ s ∧ q.c ∈ s

/-- For three labels in the tree, this is the clade characterization of
LCA(a,b) lying strictly below LCA(a,b,c). -/
def displays (t : Tree α) (q : Triple α) : Prop :=
  ∃ c ∈ clades t, q.a ∈ c ∧ q.b ∈ c ∧ q.c ∉ c

/-- A subtree only has to satisfy evidence supported entirely on its labels. -/
def compatible (e : Evidence α) (t : Tree α) : Prop :=
  (∀ q ∈ e.triples, active q (labels t) → displays t q) ∧
  (∀ g ∈ e.required, g ⊆ labels t → g ∈ clades t) ∧
  (∀ g ∈ e.forbidden, g ∉ clades t)

/-- The local test separates no active triple's first pair. A required
proper clade of the parent must fit in one of the two children. -/
def splitOK (e : Evidence α) (l r : Finset α) : Prop :=
  (∀ q ∈ e.triples, active q (l ∪ r) →
    (q.a ∈ l ∧ q.b ∈ l) ∨ (q.a ∈ r ∧ q.b ∈ r)) ∧
  (∀ g ∈ e.required, g ⊆ l ∪ r → g ≠ l ∪ r → g ⊆ l ∨ g ⊆ r) ∧
  l ∪ r ∉ e.forbidden

private theorem valid_child_triples {l r : Tree α} (hd : Disjoint (labels l) (labels r))
    {q : Triple α} (ha : active q (labels l)) (hh : displays (.fork l r) q) : displays l q := by
  obtain ⟨g,hg,h1,h2,h3⟩ := hh
  simp only [clades, Finset.mem_insert, Finset.mem_union] at hg
  rcases hg with h|h|h
  · exact False.elim (h3 (h ▸ Finset.mem_union_left _ ha.2.2))
  · exact ⟨g,h,h1,h2,h3⟩
  · exact False.elim (Finset.disjoint_left.mp hd ha.1 (clade_subset h h1))

private theorem valid_child_clades {l r : Tree α} (hd : Disjoint (labels l) (labels r))
    {g : Finset α} (hne : g.Nonempty) (hsub : g ⊆ labels l) (hg : g ∈ clades (.fork l r)) :
    g ∈ clades l := by
  simp only [clades, Finset.mem_insert, Finset.mem_union] at hg
  rcases hg with hg|hg|hg
  · obtain ⟨i,hi⟩ := labels_nonempty r
    exact False.elim (Finset.disjoint_left.mp hd (hsub (hg ▸ Finset.mem_union_right _ hi)) hi)
  · exact hg
  · obtain ⟨i,hi⟩ := hne
    exact False.elim (Finset.disjoint_left.mp hd (hsub hi) (clade_subset hg hi))

private theorem compatible_swap {e : Evidence α} {l r : Tree α}
    (hh : compatible e (.fork l r)) : compatible e (.fork r l) := by
  simpa only [compatible, displays, labels, clades, Finset.union_comm (labels r),
    Finset.union_comm (clades r)] using hh

private theorem child_compatible {e : Evidence α} {l r : Tree α}
    (hd : Disjoint (labels l) (labels r)) (hne : ∀ g ∈ e.required, g.Nonempty)
    (h : compatible e (.fork l r)) : compatible e l := by
  refine ⟨?_,?_,?_⟩
  · intro q hq ha
    apply valid_child_triples hd ha (h.1 q hq ?_)
    exact ⟨Finset.mem_union_left _ ha.1, Finset.mem_union_left _ ha.2.1, Finset.mem_union_left _ ha.2.2⟩
  · intro g hg hsub
    exact valid_child_clades hd (hne g hg) hsub (h.2.1 g hg (hsub.trans Finset.subset_union_left))
  · intro g hg hin
    exact h.2.2 g hg (by simp [clades,hin])

private theorem parent_displays {l r : Tree α} {q : Triple α} (ha : q.a ∈ labels l) (hb : q.b ∈ labels l)
    (hc : active q (labels l) → displays l q) : displays (.fork l r) q := by
  by_cases hz : q.c ∈ labels l
  · obtain ⟨g,hg,h1,h2,h3⟩ := hc ⟨ha,hb,hz⟩
    exact ⟨g,by simp [clades,hg],h1,h2,h3⟩
  · exact ⟨labels l,by simp [clades,root_clade],ha,hb,hz⟩

/-- The root decomposition is sound and complete for the conjunction of
all three observation types. It applies to any number of constraints. -/
theorem compatible_fork_iff (e : Evidence α) (l r : Tree α)
    (hd : Disjoint (labels l) (labels r)) (hne : ∀ g ∈ e.required, g.Nonempty) :
    compatible e (.fork l r) ↔ splitOK e (labels l) (labels r) ∧ compatible e l ∧ compatible e r := by
  constructor
  · intro h
    refine ⟨⟨?_,?_,?_⟩,child_compatible hd hne h,child_compatible hd.symm hne (compatible_swap h)⟩
    · intro q hq ha
      obtain ⟨g,hg,h1,h2,h3⟩ := h.1 q hq ha
      simp only [clades, Finset.mem_insert, Finset.mem_union] at hg
      rcases hg with hg|hg|hg
      · exact False.elim (h3 (hg ▸ ha.2.2))
      · exact Or.inl ⟨clade_subset hg h1,clade_subset hg h2⟩
      · exact Or.inr ⟨clade_subset hg h1,clade_subset hg h2⟩
    · intro g hg hs hn
      have hgc := h.2.1 g hg hs
      simp only [clades, Finset.mem_insert, Finset.mem_union] at hgc
      exact (hgc.resolve_left hn).imp clade_subset clade_subset
    · intro hf
      exact h.2.2 _ hf (root_clade _)
  · rintro ⟨hs,hl,hr⟩
    refine ⟨?_,?_,?_⟩
    · intro q hq ha
      rcases hs.1 q hq ha with h|h
      · exact parent_displays h.1 h.2 (hl.1 q hq)
      · have hp : displays (.fork r l) q := parent_displays h.1 h.2 (hr.1 q hq)
        simpa only [displays,clades,Finset.union_comm (labels r), Finset.union_comm (clades r)] using hp
    · intro g hg hsub
      by_cases hx : g = labels l ∪ labels r
      · simp [clades,hx]
      · rcases hs.2.1 g hg hsub hx with h|h
        · simp [clades,hl.2.1 g hg h]
        · simp [clades,hr.2.1 g hg h]
    · intro g hg hcl
      simp only [clades, Finset.mem_insert, Finset.mem_union] at hcl
      rcases hcl with hh|hh|hh
      · exact hs.2.2 (hh ▸ hg)
      · exact hl.2.2 g hg hh
      · exact hr.2.2 g hg hh

instance (q : Triple α) (s : Finset α) : Decidable (active q s) := by unfold active; infer_instance
instance (t : Tree α) (q : Triple α) : Decidable (displays t q) := by unfold displays; infer_instance
instance (e : Evidence α) (t : Tree α) : Decidable (compatible e t) := by unfold compatible; infer_instance
instance (e : Evidence α) (l r : Finset α) : Decidable (splitOK e l r) := by unfold splitOK; infer_instance

def height : Tree α → ℕ
  | .leaf _ => 0
  | .fork l r => max (height l) (height r) + 1

private def leafCandidates (e : Evidence α) (s : Finset α) :=
  (s.filter (fun i => s = {i} ∧ compatible e (.leaf i))).image Tree.leaf

private def forks (e : Evidence α) (s : Finset α) (child : Finset α → Finset (Tree α)) :=
  s.powerset.biUnion (fun l => if splitOK e l (s \ l) then
    Finset.image₂ Tree.fork (child l) (child (s \ l)) else ∅)

/-- An executable all-subsets generator. The recursion counter bounds tree
height and also terminates unsuccessful empty/full split attempts. -/
def generate (e : Evidence α) : ℕ → Finset α → Finset (Tree α)
  | 0, s => leafCandidates e s
  | n+1, s => leafCandidates e s ∪ forks e s (generate e n)

private theorem mem_leaves_iff (e : Evidence α) (s : Finset α) (t : Tree α) :
    t ∈ leafCandidates e s ↔ ∃ i, t=.leaf i ∧ s={i} ∧ compatible e (.leaf i) := by
  constructor
  · intro h
    obtain ⟨i,hi,hh⟩ := Finset.mem_image.mp h
    exact ⟨i,hh.symm,(Finset.mem_filter.mp hi).2⟩
  · rintro ⟨i,rfl,rfl,h⟩
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨by simp,rfl,h⟩,rfl⟩

private theorem mem_forks_iff (e : Evidence α) (s : Finset α) (t : Tree α)
    (child : Finset α → Finset (Tree α)) :
    t ∈ forks e s child ↔ ∃ l ⊆ s, splitOK e l (s \ l) ∧
      ∃ a ∈ child l, ∃ b ∈ child (s \ l), t = Tree.fork a b := by
  constructor
  · intro h
    obtain ⟨l,hl,ht⟩ := Finset.mem_biUnion.mp h
    by_cases hk : splitOK e l (s \ l)
    · rw [if_pos hk] at ht
      obtain ⟨a,ha,b,hb,hh⟩ := Finset.mem_image₂.mp ht
      exact ⟨l,Finset.mem_powerset.mp hl,hk,a,ha,b,hb,hh.symm⟩
    · simp [hk] at ht
  · rintro ⟨l,hl,hk,a,ha,b,hb,rfl⟩
    exact Finset.mem_biUnion.mpr ⟨l,Finset.mem_powerset.mpr hl, by
      rw [if_pos hk]
      exact Finset.mem_image₂.mpr ⟨a,ha,b,hb,rfl⟩⟩

theorem generate_spec (e : Evidence α) (hne : ∀ g ∈ e.required, g.Nonempty)
    (n : ℕ) (s : Finset α) (t : Tree α) :
    t ∈ generate e n s ↔ labels t = s ∧ distinct t ∧ compatible e t ∧ height t ≤ n := by
  induction n generalizing s t with
  | zero =>
    rw [generate, mem_leaves_iff]
    constructor
    · rintro ⟨i,rfl,rfl,h⟩
      exact ⟨rfl, trivial, h, by simp [height]⟩
    · rintro ⟨hs,_,hc,hh⟩
      cases t with
      | leaf i => exact ⟨i,rfl,hs.symm,hc⟩
      | fork l r => simp [height] at hh
  | succ n ih =>
    rw [generate, Finset.mem_union, mem_leaves_iff, mem_forks_iff]
    constructor
    · rintro (⟨i,rfl,rfl,h⟩ | ⟨l,hs,hk,a,ha,b,hb,rfl⟩)
      · exact ⟨rfl,trivial,h,by simp [height]⟩
      · obtain ⟨hLa,hda,hca,hha⟩ := (ih _ _).mp ha
        obtain ⟨hLb,hdb,hcb,hhb⟩ := (ih _ _).mp hb
        have hd : Disjoint (labels a) (labels b) := by rw [hLa,hLb]; exact Finset.disjoint_sdiff
        refine ⟨?_,⟨hd,hda,hdb⟩,(compatible_fork_iff e a b hd hne).mpr ⟨?_,hca,hcb⟩,?_⟩
        · exact (congrArg₂ (fun L R : Finset α => L ∪ R) hLa hLb).trans (Finset.union_sdiff_of_subset hs)
        · rwa [hLa,hLb]
        · simp only [height]
          omega
    · rintro ⟨hs,hd,hc,hh⟩
      cases t with
      | leaf i => exact Or.inl ⟨i,rfl,hs.symm,hc⟩
      | fork a b =>
        right
        obtain ⟨hab,hda,hdb⟩ := hd
        obtain ⟨hk,hca,hcb⟩ := (compatible_fork_iff e a b hab hne).mp hc
        have hu : labels a ∪ labels b = s := hs
        have hdiff : s \ labels a = labels b := by rw [← hu, Finset.union_sdiff_cancel_left hab]
        refine ⟨labels a,hu ▸ Finset.subset_union_left,?_,a,?_,b,?_,rfl⟩
        · rwa [hdiff]
        · apply (ih _ _).mpr
          exact ⟨rfl,hda,hca,by simp only [height] at hh; omega⟩
        · apply (ih _ _).mpr
          exact ⟨hdiff.symm,hdb,hcb,by simp only [height] at hh; omega⟩

theorem height_lt_card (t : Tree α) (hd : distinct t) : height t < (labels t).card := by
  induction t with
  | leaf i => simp [height,labels]
  | fork l r hl hr =>
    obtain ⟨hab,hdl,hdr⟩ := hd
    have h₁ := hl hdl
    have h₂ := hr hdr
    simp only [height,labels,Finset.card_union_of_disjoint hab]
    omega

/-- All labeled trees compatible with the observations, with no supplied
height or leaf-count cutoff. No compatibility witness is lost. -/
theorem generate_all (e : Evidence α) (hne : ∀ g ∈ e.required, g.Nonempty)
    (s : Finset α) (t : Tree α) :
    t ∈ generate e s.card s ↔ labels t = s ∧ distinct t ∧ compatible e t := by
  rw [generate_spec e hne]
  constructor
  · rintro ⟨hl,hd,hc,_⟩
    exact ⟨hl,hd,hc⟩
  · rintro ⟨hl,hd,hc⟩
    exact ⟨hl,hd,hc,hl ▸ (height_lt_card t hd).le⟩

section Unordered
variable {β : Type*} [LinearOrder β]

/-- Equality of leaf-labeled rooted shapes allowing an independent
exchange of the two children at any internal vertex. -/
inductive SameShape : Tree β → Tree β → Prop where
  | leaf (x : β) : SameShape (.leaf x) (.leaf x)
  | aligned {a a' b b'} : SameShape a a' → SameShape b b' →
      SameShape (.fork a b) (.fork a' b')
  | swapped {a a' b b'} : SameShape a a' → SameShape b b' →
      SameShape (.fork a b) (.fork b' a')

def leastLabel (t : Tree β) := (labels t).min' (labels_nonempty t)

private theorem least_ne {a b : Tree β} (h : Disjoint (labels a) (labels b)) :
    leastLabel a ≠ leastLabel b := by
  intro he
  have ha : leastLabel a ∈ labels a := Finset.min'_mem _ _
  have hb : leastLabel b ∈ labels b := Finset.min'_mem _ _
  exact Finset.disjoint_left.mp h ha (he ▸ hb)

def orient : Tree β → Tree β
  | .leaf x => .leaf x
  | .fork a b =>
    if leastLabel a < leastLabel b then .fork (orient a) (orient b) else .fork (orient b) (orient a)

theorem orient_same (t : Tree β) : SameShape t (orient t) := by
  induction t with
  | leaf x => exact .leaf x
  | fork a b ha hb =>
    unfold orient
    split
    · exact .aligned ha hb
    · exact .swapped ha hb

theorem same_labels {a b : Tree β} (h : SameShape a b) : labels a = labels b := by
  induction h with
  | leaf _ => rfl
  | aligned _ _ hl hr => simp only [labels,hl,hr]
  | swapped _ _ hl hr => simp only [labels,hl,hr]; exact Finset.union_comm _ _

theorem same_clades {a b : Tree β} (h : SameShape a b) : clades a = clades b := by
  induction h with
  | leaf _ => rfl
  | aligned h₁ h₂ hl hr => simp only [clades,same_labels h₁,same_labels h₂,hl,hr]
  | swapped h₁ h₂ hl hr => simp only [clades,same_labels h₁,same_labels h₂,hl,hr]; congr 1 <;> exact Finset.union_comm _ _

theorem same_distinct {a b : Tree β} (h : SameShape a b) : distinct a ↔ distinct b := by
  induction h with
  | leaf _ => rfl
  | aligned h₁ h₂ hl hr => simp only [distinct,same_labels h₁,same_labels h₂,hl,hr]
  | swapped h₁ h₂ hl hr =>
    simp only [distinct,same_labels h₁,same_labels h₂,hl,hr]
    constructor <;> rintro ⟨hd,hl,hr⟩ <;> exact ⟨hd.symm,hr,hl⟩

theorem same_compatible (e : Evidence β) {a b : Tree β} (h : SameShape a b) :
    compatible e a ↔ compatible e b := by simp only [compatible, displays, same_labels h,same_clades h]

private theorem same_least {a b : Tree β} (h : SameShape a b) : leastLabel a = leastLabel b := by
  unfold leastLabel
  congr 1
  exact same_labels h

theorem orient_eq_of_same {a b : Tree β} (h : SameShape a b) (hd : distinct a) :
    orient a = orient b := by
  induction h with
  | leaf _ => rfl
  | aligned h₁ h₂ hl hr =>
    obtain ⟨_,hda,hdb⟩ := hd
    simp only [orient,same_least h₁,same_least h₂,hl hda,hr hdb]
  | @swapped a a' b b' h₁ h₂ hl hr =>
    obtain ⟨hd,hda,hdb⟩ := hd
    have hn := least_ne hd
    simp only [orient,← same_least h₁,← same_least h₂,hl hda,hr hdb]
    rcases lt_or_gt_of_ne hn with hh|hh <;> simp [hh,not_lt.mpr hh.le]

/-- A canonical representative puts the child carrying the root set's
minimum label first at each split. -/
def unordered (e : Evidence β) (s : Finset β) := (generate e s.card s).image orient

theorem unordered_spec (e : Evidence β) (hne : ∀ g ∈ e.required, g.Nonempty)
    (s : Finset β) (t : Tree β) :
    t ∈ unordered e s ↔ labels t = s ∧ distinct t ∧ compatible e t ∧ orient t = t := by
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hs,hd,hc⟩ := (generate_all e hne s a).mp ha
    have he := orient_same a
    exact ⟨(same_labels he).symm.trans hs,(same_distinct he).mp hd,(same_compatible e he).mp hc,
      (orient_eq_of_same he hd).symm⟩
  · rintro ⟨hs,hd,hc,ho⟩
    exact Finset.mem_image.mpr ⟨t,(generate_all e hne s t).mpr ⟨hs,hd,hc⟩,ho⟩

end Unordered

/-- Weighted external depth and its mass, evaluated in one recursion. -/
def massDepth (w : α → ℕ) : Tree α → ℕ × ℕ
  | .leaf x => (w x,0)
  | .fork l r =>
    let a := massDepth w l
    let b := massDepth w r
    (a.1+b.1,a.2+b.2+a.1+b.1)

section FourLeaf
private def exampleEvidence : Evidence ℕ := ⟨{⟨0,1,2⟩},∅,∅⟩
private def exampleWeights : ℕ → ℕ
  | 0 => 1
  | 1 => 7
  | 2 => 6
  | _ => 4

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
/-- The example ab|c permits five rooted unordered trees. Its depth extrema
35 and 41 are both attained. -/
theorem fourLeaf_depths :
    let ts := unordered exampleEvidence {0,1,2,3}
    let depths := ts.image (fun t => (massDepth exampleWeights t).2)
    ts.card = 5 ∧ 35 ∈ depths ∧ 41 ∈ depths ∧ ∀ n ∈ depths, 35 ≤ n ∧ n ≤ 41 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
/-- Treating the pair itself as a required clade changes both endpoints. -/
theorem fourLeaf_pairClade_depths :
    let e := {exampleEvidence with required := {{0,1}}}
    let ts := unordered e {0,1,2,3}
    let depths := ts.image (fun t => (massDepth exampleWeights t).2)
    ts.card = 3 ∧ 36 ∈ depths ∧ 40 ∈ depths ∧ ∀ n ∈ depths, 36 ≤ n ∧ n ≤ 40 := by decide

end FourLeaf
end RootedTriplets
