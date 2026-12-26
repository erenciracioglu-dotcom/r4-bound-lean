module

public import FourTermBound.DVReflection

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



open Signal.Selection
variable {K₀ : Vec d →ₗ[ℝ] Vec d} {T : Vec f →ₗ[ℝ] Vec d} {M₀ : DK.Frame f}
  {P : DI.Sample.Path n J.n} {g₀ : Orbit J.n d k} {H₀ : AddSubgroup (Vec k)}


open Cluster
variable (g : Orbit n d k)


lemma zero_rat (hL : 0 ≤ L) : RationalAt L (n:=n) (d:=d) 0 :=
  ⟨1,Nat.zero_lt_one,by rw [Nat.cast_one]; exact one_le_exp hL,Fractions.zero _⟩

lemma zero_slow : Slow J L (d:=d) 0 :=
  fun _ _ _ => by simp; positivity

lemma reflection_valid (hf : Data F b) (hL : 3*b ≤ L) :
    (reflection F.G g).Valid F.G L := by
  have h₀ := hf.large
  have hp : 0 ≤ L := by linarith only [h₀,hL]
  have hh := law_height hf hL
  have ht : LowMap L (LinearMap.id : Vec d →ₗ[ℝ] Vec d) :=
    ⟨fun x t hs hx i => (hx i).trans (le_mul_of_one_le_left hs (one_le_exp hp)),
      1,Nat.zero_lt_one,by rw [Nat.cast_one]; exact one_le_exp hp,
      fun p => ⟨p,by simp⟩⟩
  refine ⟨by linarith only [h₀,hL],by linarith only [hf.central,h₀,hL],
    by linarith only [hf.horiz,h₀,hL],DK.Frame.start_good hp,DK.Frame.start_good hp,hh,
    hh.negative,ht,?_,?_⟩
  · refine ⟨fun _ => ⟨0,by simp [reflection,asReal_zero]⟩,fun _ _ hs _ _ => ?_⟩
    simp only [reflection,LinearMap.zero_apply,Pi.zero_apply,abs_zero]
    positivity
  intro x y hx hy i _
  have hx' := diagonal hx
  have hy' := diagonal hy
  simp only [joint,reflection,rows_identity,negative.cross,hx',hy',add_neg_cancel,Pi.zero_apply]

lemma no_correction (G : Law d k) (u : Vec d) : correction G 0 u 0 = 0 := by
  rw [correction,Signal.cross_reverse G 0,Law.cross_zero,Law.cross_zero,neg_zero,add_zero]

def reflected (H₀ : AddSubgroup (Vec k)) (P : DI.Sample.Path n J.n)
    (hL : 0 ≤ L) : (reflection G g).Common G H₀ J L P (pull g P) where
  e := 0
  r₀ := 0
  a := 0
  E := 0
  R := 0
  es := zero_slow
  Es := zero_slow
  rr := zero_rat hL
  Rr := zero_rat hL
  z := 0
  t := 0
  zs := zero_slow
  tr := zero_rat hL
  zp := pure_zero
  tp := pure_zero
  kernel z hz := by
    rw [full_zero hz]
    exact H₀.zero_mem
  fast _ := by
    apply ((DK.Frame.start d).mem _).mpr
    simp [DK.Frame.start]
  hor y := by
    simp only [reflection,middle,onSlope,complement,
      AddMonoidHom.zero_apply,AddMonoidHom.comp_apply,LinearMap.id_apply,
      LinearMap.zero_apply,add_zero,zero_add,sub_zero]
    exact congrArg Prod.fst (principal.pull g P y)
  rows y _ _ := by
    simp only [reflection,AddMonoidHom.zero_apply,pairCorrection,no_correction,
      principal.pull,rows_identity,Pi.zero_apply,zero_sub,add_neg_cancel,add_zero,sub_zero]

end DH
end FourTerm
