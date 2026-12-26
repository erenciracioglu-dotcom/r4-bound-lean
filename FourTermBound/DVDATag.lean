module

public import FourTermBound.DVDASkew

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DG.Skew
variable {G : Type} [AddCommGroup G] {A B D : Finset G} {a b c : G → ℂ}
  {x y w z : G} {L t : ℝ}

def tag (B : Finset G) (f : G → G) (a : G → ℂ) (p : G) :=
  ∑ x ∈ B, if f x = p then a x else 0

omit [AddCommGroup G] in
lemma tag_sum {f : G → G} (h : ∀ x ∈ B, f x ∈ D) (a g : G → ℂ) :
    ∑ p ∈ D, tag B f a p * g p = ∑ x ∈ B, a x * g (f x) := by
  simp only [tag,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x hx => by rw [sum_ite_eq,ite_eq_left (h x hx)]

omit [AddCommGroup G] in
lemma tag_cap {f : G → G} (hi : ∀ x ∈ B, ∀ y ∈ B, f x = f y → x = y)
    (ha : UnitOn B a) (p : G) : ‖tag B f a p‖ ≤ 1 := by
  by_cases h : ∃ x ∈ B, f x = p
  · obtain ⟨x,hx,rfl⟩ := h
    rw [tag,sum_eq_single_of_mem x hx,ite_eq_left rfl]
    · exact ha _ hx
    exact fun y hy hn => ite_eq_right (fun he => hn (hi y hy x hx he))
  push Not at h
  rw [tag,sum_eq_zero (fun x hx => ite_eq_right (h x hx)),norm_zero]
  norm_num

lemma shifted {g : G → ℂ} (hd : Domain B D c) (K : Form G) (hx : x ∈ B) (hy : y ∈ B) :
    ∑ p ∈ D, ∑ q ∈ D,
      tag B (fun u => u-x) g p * tag B (fun v => v+v-y) (fun v => conj (g v)) q *
        conj (K.F (x+p) (y+q)) = moment K B g := by
  simp only [mul_assoc,← mul_sum]
  rw [tag_sum (fun u hu => hd.pair x hx u hu)]
  apply sum_congr rfl
  intro u _
  rw [tag_sum (fun v hv => hd.twice y hy v hv)]
  simp only [mul_sum,add_sub_cancel,mul_assoc]

end DG.Skew
end FourTerm
