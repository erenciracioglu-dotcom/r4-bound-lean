module

public import FourTermBound.DVCubeSquare

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
open DM DM.Cube
variable {α κ : Type} [Fintype α] {n j q : ℕ} {X : Data n j}

def bits (s : Face j) := insert (none:Var j) (s.image some)

lemma sum_bits (s : Face j) (f : Var j → ℤ) :
    ∑ i ∈ bits s, f i = f none + ∑ i ∈ s, f (some i) := by
  rw [bits,sum_insert (by simp),sum_image (fun _ _ _ _ h => Option.some.inj h)]

lemma vertex_bits (X : Data n j) (s : Face j) (i : Var n) :
    vertex (hom X) s i = ∑ l ∈ bits s, hom X l i := by
  rw [sum_bits,vertex,Pi.add_apply,Finset.sum_apply]

def value (A : Tensor n → ℤ) (v : Var n → ℤ) :=
  ∑ i, ∑ l, A (i,l) * v i * v l

def result (f : Pos j → ℤ) (s : Face j) : ℤ :=
  f (.inl none) + (∑ i ∈ s, f (.inl (some i))) +
    ∑ i ∈ s, ∑ l ∈ s, if h : i < l then f (.inr ⟨(i,l),h⟩) else 0

lemma diagonal (s : Face j) (f : Fin j → Fin j → ℤ) :
    ∑ i ∈ s, ∑ l ∈ s, f i l = (∑ i ∈ s, f i i) +
      ∑ i ∈ s, ∑ l ∈ s, if i < l then f i l + f l i else 0 := by
  have e (i l : Fin j) : f i l = (if i=l then f i i else 0) +
      (if i < l then f i l else 0) + (if l < i then f i l else 0) := by
    rcases lt_trichotomy i l with h|rfl|h
    · simp [h,h.ne,h.not_gt]
    · simp
    simp [h,h.ne',h.not_gt]
  have ed (i) (hi : i ∈ s) : ∑ l ∈ s, (if i=l then f i i else 0) = f i i := by simp [hi]
  conv_lhs => enter [2,i,2,l]; rw [e]
  simp only [sum_add_distrib]
  rw [sum_congr rfl ed,add_assoc]
  congr 1
  rw [sum_comm (f:=fun i l => if l < i then f i l else 0)]
  simp only [← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by split <;> simp

lemma read_collect (A : Tensor j → ℤ) (s : Face j) :
    ∑ i ∈ bits s, ∑ l ∈ bits s, A (i,l) = result (collect j A) s := by
  change _ = result (gather A) s
  simp only [sum_bits,result,gather,sum_add_distrib]
  rw [diagonal s (fun i l => A (some i,some l))]
  simp only [dite_eq_ite]
  ring

lemma read_square (X : Data n j) (A : Tensor n → ℤ) (s : Face j) :
    value A (vertex (hom X) s) = result (square X A) s := by
  rw [square,AddMonoidHom.comp_apply,← read_collect]
  simp only [value,vertex_bits]
  have he (i l : Var n) : A (i,l) * (∑ k ∈ bits s, hom X k i) * (∑ k ∈ bits s, hom X k l) =
      ∑ k ∈ bits s, ∑ t ∈ bits s, A (i,l) * hom X k i * hom X t l := by
    conv_lhs => lhs; rw [mul_sum]
    rw [sum_mul]
    simp only [mul_sum]
  simp only [he]
  calc
    _ = ∑ i, ∑ k ∈ bits s, ∑ l, ∑ t ∈ bits s, A (i,l)*hom X k i*hom X t l :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ k ∈ bits s, ∑ i, ∑ l, ∑ t ∈ bits s, A (i,l)*hom X k i*hom X t l := sum_comm
    _ = ∑ k ∈ bits s, ∑ i, ∑ t ∈ bits s, ∑ l, A (i,l)*hom X k i*hom X t l :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

end Cubes
end FourTerm
