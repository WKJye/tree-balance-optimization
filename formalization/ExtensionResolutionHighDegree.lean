import ExtensionResolution

/-! E03. A soft vertex with at least four children admits two full binary
refinements whose numerators agree and whose weighted depths differ strictly. -/
noncomputable section
namespace ExtensionExtrema.Resolution
open CloneTree Real

def Layout.rename (g : ι → κ) : Layout ι → Layout κ
  | .hole i => .hole (g i)
  | .fork n c => .fork n (fun j => (c j).rename g)

private theorem Layout.fill_rename (q : Layout ι) (g : ι → κ) (c : κ → CloneTree) :
    (q.rename g).fill c = q.fill (c ∘ g) := by
  induction q with
  | hole i => rfl
  | fork n f ih => simp [rename,fill,ih]

private theorem Layout.fold_rename (q : Layout ι) (g : ι → κ) (v : κ → ℝ) :
    (q.rename g).fold v = q.fold (v ∘ g) := by
  induction q with
  | hole i => rfl
  | fork n f ih => simp [rename,fold,ih]

def Layout.Binary : Layout ι → Prop
  | .hole _ => True
  | .fork n c => n=2 ∧ ∀ j, (c j).Binary

def Frame.Binary (p : Frame n) := p.arity=2 ∧ ∀ j,(p.children j).Binary

private theorem Layout.binary_rename (q : Layout ι) (g : ι → κ) (hb : q.Binary) :
    (q.rename g).Binary := by
  induction q with
  | hole => trivial
  | fork n f ih => exact ⟨hb.1,fun j => ih j (hb.2 j)⟩

/-- Place an existing grouping one level down and attach one additional block. -/
def extend (p : Frame n) : Frame (n+1) where
  arity := 2
  children := ![.hole 0, .fork p.arity (fun j => (p.children j).rename Fin.succ)]
  uses v := by simp [Fin.sum_univ_two,Layout.fold,Layout.fold_rename,p.uses,Fin.sum_univ_succ]

private theorem extend_binary {p : Frame n} (h : p.Binary) : (extend p).Binary := by
  refine ⟨rfl,?_⟩
  intro j
  fin_cases j
  · trivial
  · exact ⟨h.1,fun j => (p.children j).binary_rename Fin.succ (h.2 j)⟩

private def bin (a b : CloneTree) := CloneTree.node 0 2 ![a,b]

private theorem bin_parts (a b : CloneTree) :
    (bin a b).mass=a.mass+b.mass ∧
    (bin a b).num=(h (a.mass+b.mass)-h a.mass-h b.mass)/log 2+a.num+b.num ∧
    (bin a b).den=a.mass+b.mass+a.den+b.den := by
  simp [bin,num,mass,den,Fin.sum_univ_two,sub_add_eq_sub_sub,add_assoc]

private theorem atom_mass (p : Frame n) (m : Fin n → ℝ) : (p.atom m).mass=∑ i,m i := by
  simpa [tip,mass] using (p.parts 0 (fun i => tip (m i))).1

private theorem extend_atom (p : Frame n) (m : Fin (n+1) → ℝ) :
    (extend p).atom m = bin (tip (m 0)) (p.atom (m ∘ Fin.succ)) := by
  unfold Frame.atom Frame.build bin
  congr 1
  funext j
  fin_cases j
  · rfl
  · simp [extend,Layout.fill,Layout.fill_rename,Function.comp_def]

private def pairH (a b : Layout ι) : Layout ι := .fork 2 ![a,b]

private def quartet (left right : Layout (Fin 4))
    (h : ∀ v, left.fold v+right.fold v=∑ i,v i) : Frame 4 :=
  ⟨2,![left,right],fun v => by simpa [Fin.sum_univ_two] using h v⟩

private def flat : Frame 4 := quartet (pairH (.hole 0) (.hole 1)) (pairH (.hole 2) (.hole 3))
  (fun v => by simp [pairH,Layout.fold,Fin.sum_univ_two,Fin.sum_univ_four]; ring)
private def combA : Frame 4 := quartet (.hole 0) (pairH (.hole 1) (pairH (.hole 2) (.hole 3)))
  (fun v => by simp [pairH,Layout.fold,Fin.sum_univ_two,Fin.sum_univ_four]; ring)
private def combD : Frame 4 := quartet (.hole 3) (pairH (.hole 1) (pairH (.hole 2) (.hole 0)))
  (fun v => by simp [pairH,Layout.fold,Fin.sum_univ_two,Fin.sum_univ_four]; ring)

private theorem quartet_binary : flat.Binary ∧ combA.Binary ∧ combD.Binary := by
  simp [Frame.Binary,flat,combA,combD,quartet,pairH,Layout.Binary,Fin.forall_fin_two]

set_option maxHeartbeats 1200000 in
private theorem quartet_values (m : Fin 4 → ℝ) :
    (combA.atom m).num=(flat.atom m).num ∧ (combD.atom m).num=(flat.atom m).num ∧
    (combA.atom m).den-(flat.atom m).den=m 2+m 3-m 0 ∧
    (combD.atom m).den-(flat.atom m).den=m 2+m 0-m 3 ∧
    (flat.atom m).den=2*(∑ i,m i) := by
  simp [flat,combA,combD,quartet,pairH,Layout.fill,Frame.atom,Frame.build,num,den,mass,tip,
    Fin.sum_univ_two,Fin.sum_univ_four,add_assoc,add_left_comm,add_comm]
  ring_nf
  trivial

private theorem flat_pos (m : Fin 4 → ℝ) (hm : ∀ j, 0<m j) : 0<(flat.atom m).num := by
  have ident : (flat.atom m).num =
      ((h ((m 0+m 1)+(m 2+m 3))-h (m 0+m 1)-h (m 2+m 3))+
       (h (m 0+m 1)-h (m 0)-h (m 1))+(h (m 2+m 3)-h (m 2)-h (m 3)))/log 2 := by
    simp [flat,quartet,pairH,Frame.atom,Frame.build,Layout.fill,tip,num,mass,h,
      Fin.sum_univ_two,add_assoc]; ring
  rw [ident]
  exact div_pos (add_pos (add_pos (WeightedBroom.gain_pos (add_pos (hm 0) (hm 1)) (add_pos (hm 2) (hm 3)))
    (WeightedBroom.gain_pos (hm 0) (hm 1))) (WeightedBroom.gain_pos (hm 2) (hm 3))) (log_pos (by norm_num))

/-- The two witnesses use every original child exactly once and are fully
binary. Their local numerators are equal and positive. -/
theorem high_degree_witnesses (n : ℕ) (hn : 4≤n) (m : Fin n → ℝ) (hm : ∀ i, 0<m i) :
    ∃ p q : Frame n, p.Binary ∧ q.Binary ∧ 0<(p.atom m).num ∧
      (p.atom m).num=(q.atom m).num ∧ 0<(p.atom m).den ∧ (p.atom m).den<(q.atom m).den := by
  obtain ⟨s,rfl⟩ : ∃ s, n=4+s := ⟨n-4,by omega⟩
  induction s with
  | zero =>
    obtain ⟨x,y,a,b,d⟩ := quartet_values m
    have dp : 0<(flat.atom m).den := by
      rw [d,Fin.sum_univ_four]; linarith [hm 0,hm 1,hm 2,hm 3]
    by_cases ha : (flat.atom m).den < (combA.atom m).den
    · exact ⟨flat,combA,quartet_binary.1,quartet_binary.2.1,flat_pos m hm,x.symm,dp,ha⟩
    · exact ⟨flat,combD,quartet_binary.1,quartet_binary.2.2,flat_pos m hm,y.symm,dp,by linarith [hm 2]⟩
  | succ s ih =>
    let tail := m ∘ Fin.succ
    obtain ⟨p,q,bp,bq,np,eq,dp,lt⟩ := ih (by omega) tail (fun j => hm j.succ)
    have mp : 0<(p.atom tail).mass := by
      rw [atom_mass]
      exact Finset.sum_pos (fun j _ => hm j.succ) Finset.univ_nonempty
    have e : (p.atom tail).mass=(q.atom tail).mass := by rw [atom_mass,atom_mass]
    have n := WeightedBroom.gain_pos (hm 0) mp
    change 0<h (m 0+(p.atom tail).mass)-h (m 0)-h (p.atom tail).mass at n
    have pos := div_pos n (log_pos (by norm_num : (1:ℝ)<2))
    refine ⟨extend p,extend q,extend_binary bp,extend_binary bq,?_,?_,?_,?_⟩ <;>
      simp only [extend_atom,←show m ∘ Fin.succ=tail from rfl, (bin_parts _ _).2.1,
        (bin_parts _ _).2.2,tip,num,mass,den,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
        Nat.cast_zero,log_zero,div_zero,zero_add] <;>
      dsimp only [tail] at * <;> first | exact congrArg₂ (·+·) (by rw [e]) eq | linarith [hm 0]

/-- Hold all other local contributions fixed. A genuinely free vertex of
arity at least four gives strictly separated true global endpoints. -/
theorem positive_span_at_high_degree (n : ℕ) (hn : 4≤n) (m : Fin n → ℝ) (hm : ∀ i, 0<m i)
    (A B : ℝ) (hA : 0≤A) (hB : 0≤B) :
    ∃ p q : Frame n, p.Binary ∧ q.Binary ∧
      (A+(q.atom m).num)/(B+(q.atom m).den) < (A+(p.atom m).num)/(B+(p.atom m).den) := by
  obtain ⟨p,q,hp,hq,np,eq,dp,lt⟩ := high_degree_witnesses n hn m hm
  refine ⟨p,q,hp,hq,?_⟩
  rw [←eq,div_lt_div_iff₀ (by linarith) (by linarith)]
  exact mul_lt_mul_of_pos_left (by linarith) (by linarith)

end ExtensionExtrema.Resolution
