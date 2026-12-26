module

public import FourTermBound.DVLowAction
public import FourTermBound.DVSlowAt

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

variable {f l p : ℕ} {L B : ℝ} {S₀ : DK.Frame k}
    {G : Law d k} {W : Law f k}


open Smoothing
variable {u v : Pt n → Vec d} {C : ℝ}


variable {T : Vec d →ₗ[ℝ] Vec f}

def linearRows (R : Fin d → Pt f) : Vec f →ₗ[ℝ] Vec d where
  toFun x i := rowValue (R i) x
  map_add' x y := funext fun _ => DJ.char_add _ _ _
  map_smul' a x := by
    ext i
    simp only [rowValue,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

lemma linearRows_at (R : Fin d → Pt f) (x : Vec f) (i : Fin d) :
    linearRows R x i = rowValue (R i) x := rfl

lemma LowMap.raise (h : LowMap L T) (hh : L ≤ B) : LowMap B T := by
  obtain ⟨q,hq,hd,he⟩ := h.multiples
  exact ⟨fun x t ht hx i => (h.size x t ht hx i).trans
    (mul_le_mul_of_nonneg_right (exp_monotone hh) ht),q,hq,hd.trans (exp_monotone hh),he⟩

lemma LowMap.comp {R : Vec f →ₗ[ℝ] Vec m} (hr : LowMap B R) (ht : LowMap L T) :
    LowMap (B+L) (R.comp T) := by
  obtain ⟨p,hp,hp',h₁⟩ := hr.multiples
  obtain ⟨q,hq,hq',h₂⟩ := ht.multiples
  refine ⟨?_,p*q,Nat.mul_pos hp hq,denom_prod hp' hq',?_⟩
  · intro x t hx he
    rw [exp_add,mul_assoc]
    exact hr.size _ _ (by positivity) (ht.size _ _ hx he)
  intro v
  obtain ⟨a,ha⟩ := h₂ v
  obtain ⟨b,hb⟩ := h₁ a
  exact ⟨b,by rw [LinearMap.comp_apply,Nat.cast_mul,mul_smul,← R.map_smul,ha,hb]⟩

lemma rows_low {R : Fin d → Pt f} (hf : (f:ℝ) ≤ L)
    (h : ∀ i, smallRow (R i) (exp L)) : LowMap (2*L) (linearRows R) := by
  have hp : 0 ≤ L := (Nat.cast_nonneg _).trans hf
  refine ⟨?_,1,Nat.one_pos,by rw [Nat.cast_one]; exact one_le_exp (by positivity),?_⟩
  · intro x t ht hx i
    apply (row_cap (h i) hx (exp_pos _).le).trans
    rw [two_mul,exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hf,add_one_le_exp L]) (by positivity)
  intro p
  refine ⟨Smoothing.linear R p,?_⟩
  rw [Nat.cast_one,one_smul]
  ext j
  simp only [linearRows_at,asReal,rowValue,Smoothing.linear,Int.cast_sum,Int.cast_mul]

end DH
end FourTerm
