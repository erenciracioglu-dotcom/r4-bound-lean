module

public import FourTermBound.DVDECells
public import FourTermBound.DVDETransfer
public import FourTermBound.DVDEBudget

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

namespace Branch
open Smoothing
variable {o p x₀ : Pt I.n}

open DH Control DJ
variable {F : Test d k} {g : Orbit I.n d k} {j : Pt k} {T : Vec d → ℂ}
  {S : DK.Frame k} {U : Forms I.n}

lemma Child.wide (hc : Child I D o q V) (hd : 0 < D) (he : 2*(q:ℝ) ≤ exp L)
    (x : Pt I.n) (hx : x ∈ cell I D o) :
    ∃ z, Sized (earlier V D hd).box (exp L) z ∧ (earlier V D hd).point z = x := by
  have hh := hx.2.trans hc.belongs.symm
  choose z hz using hh
  refine ⟨z,?_,funext fun i => ?_⟩
  · intro i
    have hx' := (I.mem x).mp hx.1 i
    have hu := (I.mem V.base).mp (hc.inside _ (show V.base ∈ V.support from
      (V.mem_support _).mpr fun i => mem_image.mpr
        ⟨0,mem_Ico.mpr ⟨le_rfl,by exact_mod_cast V.nonempty i⟩,by simp⟩)).1 i
    have ht : |(D:ℤ)*z i| ≤ (I.H i:ℤ) := by rw [← hz,abs_le]; omega
    have hD : 0 < (D:ℝ) := by exact_mod_cast hd
    have ht' : |(D:ℝ)*(z i:ℝ)| ≤ (I.H i:ℝ) := by exact_mod_cast ht
    rw [abs_mul,abs_of_pos hD] at ht'
    have hf := hc.lower i
    rw [hc.step,Nat.cast_mul] at hf
    change |(z i:ℝ)| ≤ exp L*(V.len i:ℝ)
    apply le_of_mul_le_mul_left _ hD
    linarith only [ht',hf,mul_le_mul_of_nonneg_right he
      (show 0 ≤ (D:ℝ)*V.len i by positivity)]
  change V.base i+(D:ℤ)*z i = x i
  rw [← hz,add_sub_cancel]

lemma scope_cost (hb : 100000000 ≤ b) (hq : (q:ℝ) ≤ exp (b^6)) :
    2*(q:ℝ) ≤ exp (scale b) := by
  apply (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 2)).trans
  apply (mul_le_mul_of_nonneg_right
    (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1]) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [scale_low hb,basic hb (by decide : 0 < 6),hb]

end Branch

end DE
end FourTerm
