module

public import FourTermBound.DVDFDirections

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Mixing
variable {G Y : Type} [AddCommGroup G] [Fintype G]
  [AddCommGroup Y] [Fintype Y] {m p q : ℕ}

def Divisible (G : Type) [AddCommGroup G] (p : ℕ) :=
  ∀ i j : Fin p, i ≠ j → ∀ a : G, ∃ b : G, j.val • b - i.val • b = a

omit [Fintype G] in
lemma adjust (h : Divisible G p) (t u : Fin m → Fin p) (he : t ≠ u) (a : G) :
    ∃ y, evaluate G t y = 0 ∧ evaluate G u y = a := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp he
  obtain ⟨b,hb⟩ := h (t j) (u j) hj a
  let v : Fin m → G := fun i => if i = j then b else 0
  have hv (s : Fin m → Fin p) : ∑ i, (s i).val • v i = (s j).val • b := by
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · simp [v]
    exact fun i _ hi => by simp [v,hi]
  refine ⟨(-((t j).val • b),v),?_,?_⟩
  · simp only [evaluate,AddMonoidHom.coe_mk,ZeroHom.coe_mk,hv,neg_add_cancel]
  simp only [evaluate,AddMonoidHom.coe_mk,ZeroHom.coe_mk,hv]
  rw [add_comm,← sub_eq_add_neg,hb]

theorem short (h : Divisible G p) (hp : 0 < p) (m : ℕ)
    (f : G → ℝ) (hf : avg univ f = 0) :
    avg univ (fun y => (avg univ (fun t : Fin m → Fin p => f (evaluate G t y)))^2) =
      avg univ (fun x => f x^2) / (p:ℝ)^m := by
  have hs : (univ : Finset (Fin m → Fin p)).Nonempty :=
    ⟨fun _ => ⟨0,hp⟩,mem_univ _⟩
  simpa only [card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using
    direction_moment univ hs (evaluate G) (fun t _ => onto t)
      (fun t _ u _ => adjust h t u) f hf

end DF.Mixing
end FourTerm
