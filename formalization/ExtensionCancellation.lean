import ExtensionResolution
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! E03. A variable positive leaf cancels the effect of resolving a genuine
three-way multifurcation; the leaf weight lies strictly between 3 and 45. -/

noncomputable section
namespace ExtensionExtrema.Resolution.Cancellation
open CloneTree Finset Real Set

def tree (x : ℝ) (p : Action) : CloneTree :=
  .node 0 2 ![tip x,p.frame.atom (fun _ => 1)]

def baseNum (x : ℝ) := (h (x+3)-h x-h 3)/log 2+3

def value (x : ℝ) := baseNum x/(x+6)

private theorem mass_atom (p : Action) : (p.frame.atom (fun _ => 1)).mass=3 := by
  have a := (p.frame.parts 0 (fun _ => tip 1)).1
  simpa [Frame.atom,tip,mass] using a

private theorem keep_parts : (Action.keep.frame.atom (fun _ => 1)).num=3 ∧
    (Action.keep.frame.atom (fun _ => 1)).den=3 := by
  simpa [Action.extra, U,h,show 1+1+1=(3:ℝ) by norm_num,
    (log_pos (by norm_num) : 0 < log (3:ℝ)).ne'] using Action.parts (fun _ => 1) .keep

theorem tree_parts (x : ℝ) (p : Action) :
    let Δ : ℝ := if p=.keep then 0 else 2
    (tree x p).num = baseNum x + rho*Δ ∧ (tree x p).den=x+6+Δ := by
  dsimp only
  have E := equal_action 1 (by norm_num) p
  simp only [mul_one,keep_parts.1,keep_parts.2] at E
  have m : (tip x).mass=x := by simp [tip,mass]
  have n : (tip x).num=0 := by simp [tip,num,h]
  have d : (tip x).den=0 := by simp [tip,den]
  simp only [tree,num,den,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,m,n,d,
    mass_atom,zero_add,Nat.cast_ofNat,baseNum]
  rw [← sub_sub]
  constructor <;> linarith [E.1,E.2]

private theorem rho_bounds : (1:ℝ)/2<rho ∧ rho<1 := by
  have h2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have A := log_lt_log (by norm_num : (0:ℝ)<2^4) (by norm_num : (2:ℝ)^4<3^3)
  have B := log_lt_log (by norm_num : (0:ℝ)<3^3) (by norm_num : (3:ℝ)^3<2^5)
  rw [log_pow,log_pow] at A B
  have lo : (4:ℝ)/3 < log 3/log 2 := (lt_div_iff₀ h2).mpr (by norm_num at A; linarith)
  have hi : log 3/log 2 < (5:ℝ)/3 := (div_lt_iff₀ h2).mpr (by norm_num at B; linarith)
  dsimp [rho]; constructor <;> linarith

private theorem value_three : value 3=1 := by
  have hl : log (2:ℝ)≠0 := (log_pos (by norm_num)).ne'
  unfold value baseNum h
  rw [show (3:ℝ)+3 = 2*3 by norm_num,log_mul (by norm_num) (by norm_num)]
  field_simp; ring

private theorem value_fortyfive : value 45 < (1:ℝ)/2 := by
  have h2 := one_sub_inv_le_log_of_pos (by norm_num : 0 < (2:ℝ))
  norm_num at h2
  have hp : 0 < log (2:ℝ) := log_pos (by norm_num)
  have inc := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<48/45)
  rw [log_div (by norm_num) (by norm_num)] at inc
  have eq : log (48:ℝ)=log 3+4*log 2 := by
    rw [show (48:ℝ)=3*2^4 by norm_num,log_mul (by norm_num) (by norm_num),log_pow]; norm_num
  have H : (h (45+3)-h 45-h 3)/log 2 ≤ 12+3/log 2 := by
    rw [div_le_iff₀ hp]
    have H' : 3/log 2*log 2=(3:ℝ) := div_mul_cancel₀ _ hp.ne'
    norm_num [h] at inc ⊢
    nlinarith only [inc,eq,H']
  have hh : (3:ℝ)/log 2 ≤ 6 := (div_le_iff₀ hp).mpr (by linarith)
  unfold value baseNum
  apply (div_lt_iff₀ (by norm_num : (0:ℝ)<45+6)).mpr
  linarith only [H,hh]

private theorem value_continuous : ContinuousOn value (Icc 3 45) := by
  have hh : Continuous h := continuous_mul_log
  have hn : Continuous baseNum := by
    unfold baseNum
    exact ((((hh.comp (continuous_id.add continuous_const)).sub hh).sub
      continuous_const).div_const _).add continuous_const
  apply hn.continuousOn.div (continuous_id.add continuous_const).continuousOn
  intro x hx
  change x+6≠0
  linarith [hx.1]

/-- All four labelled choices (keeping the ternary split or resolving any
pair) attain the same actual tree score, with positive optional increment 2. -/
theorem exists_cancellation :
    ∃ x : ℝ, 3<x ∧ x<45 ∧ ∀ p : Action, (tree x p).score=rho := by
  have inv := intermediate_value_Icc' (show (3:ℝ)≤45 by norm_num) value_continuous
  have ht : rho ∈ Icc (value 45) (value 3) :=
    ⟨(value_fortyfive.trans rho_bounds.1).le, value_three ▸ rho_bounds.2.le⟩
  obtain ⟨x,hx,hval⟩ := inv ht
  have hleft : 3<x := lt_of_le_of_ne hx.1 (by
    rintro rfl; rw [value_three] at hval; linarith [rho_bounds.2])
  have hright : x<45 := lt_of_le_of_ne hx.2 (by
    rintro rfl; linarith [value_fortyfive,rho_bounds.1])
  refine ⟨x,hleft,hright,fun p => ?_⟩
  have hb : 0 < x+6 := by linarith
  have e := (div_eq_iff hb.ne').mp hval
  have hΔ : (0:ℝ) ≤ (if p=.keep then 0 else 2) := by split_ifs <;> norm_num
  rw [score,(tree_parts x p).1,(tree_parts x p).2,div_eq_iff (by linarith)]
  change baseNum x = rho*(x+6) at e
  rw [e]; ring

end ExtensionExtrema.Resolution.Cancellation
