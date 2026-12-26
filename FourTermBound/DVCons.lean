module

public import FourTermBound.DVRowKernel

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

def cons {α : Type} (x : α) (V : Fin n → α) : Fin (n+1) → α := Fin.cons x V

@[simp] lemma cons_zero {α : Type} (x : α) (V : Fin n → α) : cons x V 0 = x := rfl
@[simp] lemma cons_succ {α : Type} (x : α) (V : Fin n → α) (i : Fin n) :
    cons x V i.succ = V i := Fin.cons_succ _ _ _

lemma onto_cons {L : Fin n → Pt m} (hp : p.Prime) (h : Onto L p)
    {b x : Pt m} (hb : Matches p (linear L b) 0)
    (hn : ¬ (p:ℤ) ∣ pairing x b) : Onto (cons x L) p := by
  intro y
  let z : Pt n := fun i => y i.succ
  obtain ⟨v,hv⟩ := h z
  obtain ⟨u,hu⟩ := unit_inv hp hn
  let t := u * (y 0 - pairing x v)
  refine ⟨v+t • b,fun i => ?_⟩
  rw [linear_add,linear_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  refine Fin.cases ?_ (fun j => ?_) i
  · change (p:ℤ) ∣ pairing x v + t * pairing x b - y 0
    rw [show pairing x v + t * pairing x b - y 0 =
      (pairing x b * u - 1) * (y 0 - pairing x v) by unfold t; ring]
    exact dvd_mul_of_dvd_left hu _
  · simp only [linear,cons_succ]
    rw [add_sub_right_comm]
    exact dvd_add (hv j) (dvd_mul_of_dvd_right (Matches.zero_iff.mp hb j) _)

lemma visible_cons (p : ℕ) (L : Fin n → Pt m) (x b : Pt m) :
    (visible p (cons x L) b).card =
      (if ¬ (p:ℤ) ∣ pairing x b then 1 else 0) + (visible p L b).card := by
  have he {k : ℕ} (U : Fin k → Pt m) : (visible p U b).card =
      ∑ i, if ¬ (p:ℤ) ∣ pairing (U i) b then 1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one,visible]
  rw [he,he,Fin.sum_univ_succ]
  by_cases h : (p:ℤ) ∣ pairing x b <;> simp [h]

end CY
end FourTerm
