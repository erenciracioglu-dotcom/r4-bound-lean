module

public import FourTermBound.DVDHSandwich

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

variable {f g : Pt n → ℝ} {G : Law d k}

def high (f : Pt n → ℝ) (x : Pt n) := (f x + f (-x))/2 - f 0

lemma high.add (f g : Pt n → ℝ) (x : Pt n) :
    high (fun y => f y + g y) x = high f x + high g x := by
  simp only [high]
  ring

lemma high.sub (f g : Pt n → ℝ) (x : Pt n) :
    high (fun y => f y - g y) x = high f x - high g x := by
  simp only [high]
  ring

lemma high.affine (h : Affine f) (x : Pt n) : high f x = 0 := by
  obtain ⟨a,v,rfl⟩ := h
  simp [high,form,sum_neg_distrib]
  ring

lemma high.translate (h : Quadratic f) (x s : Pt n) :
    high (fun y => f (s+y)) x = high f x := by
  have he := high.affine (h.derivative s) x
  rw [high.sub] at he
  simpa only [add_comm s] using sub_eq_zero.mp he

lemma high.remainder (h : Quadratic f) : Affine (fun x => f x - high f x) := by
  obtain ⟨Q,hQ⟩ := h
  refine ⟨Q.c,Q.l,funext fun x => ?_⟩
  simp [high,← hQ,Quad.eval,form,sum_neg_distrib]
  ring

lemma increment (h : Affine f) (x s : Pt n) :
    f (s+x)-f s = f x-f 0 := by
  obtain ⟨a,v,rfl⟩ := h
  simp [form,mul_add,sum_add_distrib]

lemma reversed (h : Affine f) (x : Pt n) :
    f (-x) = 2*f 0-f x := by
  have he := high.affine h x
  unfold high at he
  linarith only [he]

end DH
end FourTerm
