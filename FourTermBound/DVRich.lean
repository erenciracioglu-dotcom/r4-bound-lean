module

public import FourTermBound.DVClear

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace CY
open DQ
variable {j s n a d k m p e q : ℕ} {D : System j s n a d k} {W : Inverse D}

variable {l r : ℕ}

lemma complete_images {L : Fin (a+k) → Pt m} (h : Onto (front a L) q) :
    ∃ A : Fin k → Pt a, ∀ y, ∃ t, Matches q (linear L t) (embed A y) := by
  obtain ⟨T,hT⟩ := right_inverse h
  let A : Fin k → Pt a := fun i j => ∑ b, L (Fin.natAdd a i) b * T b j
  have ht (y : Pt a) (i : Fin k) :
      linear L (linear T y) (Fin.natAdd a i) = linear A y i := by
    simp only [linear,A,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
  refine ⟨A,fun y => ⟨linear T y,fun i => ?_⟩⟩
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [embed,Fin.append_left]
    exact hT y j
  · rw [embed,Fin.append_right,ht,sub_self]
    exact dvd_zero _

theorem Strong.rich {U : Fin m → Pt (a+k)}
    (hp : p.Prime) (h : Strong p (r*l) a U) (hl : 0 < l)
    (hr : a+k ≤ r) (hr' : 0 < r) (e : ℕ) :
    ∃ A : Fin k → Pt a, Rich (p^e) l A U := by
  obtain ⟨E,hE,he⟩ := omit_small hp e hl hr hr' U
  obtain ⟨A,hA⟩ := complete_images (h.onto hp hE e)
  refine ⟨A,fun y z hz => ?_⟩
  have hh : l ≤ (visible (p^e) U z).card := by
    by_contra! hh
    obtain ⟨t,ht⟩ := hA y
    have hd := dvd_sub (clear_kills (he z hh) t) (pairing_mod ht z)
    rw [sub_sub_cancel] at hd
    exact hz hd
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin l) ≤
      Fintype.card (visible (p^e) U z) by simpa using hh)
  exact ⟨⟨fun i => (f i).val,fun _ _ h' => f.injective (Subtype.ext h')⟩,
    fun i => visible_iff.mp (f i).property⟩

end CY
end FourTerm
