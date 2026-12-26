module

public import FourTermBound.DVFinite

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

lemma shifted (a : Y) (f : Y → ℝ) :
    avg univ (fun y => f (y+a)) = avg univ f := by
  rw [avg,avg,Fintype.sum_equiv (Equiv.addRight a) (fun y => f (y+a)) f (fun _ => rfl)]

lemma uniform (P : Y →+ G) (hP : Function.Surjective P) (f : G → ℝ) :
    avg univ (fun y => f (P y)) = avg univ f := by
  have hh a : avg univ (fun y => f (P y + a)) = avg univ (fun y => f (P y)) := by
    obtain ⟨b,rfl⟩ := hP a
    simp_rw [← P.map_add]
    exact shifted b (fun y => f (P y))
  have ht := avg.commute univ univ (fun a y => f (P y+a))
  have hu (y) : avg univ (fun a => f (P y+a)) = avg univ f := by
    simp_rw [add_comm (P y)]
    exact shifted _ _
  simpa only [hh,hu,avg.const univ_nonempty] using ht

lemma independent (P T : Y →+ G) (h : ∀ a, ∃ b, P b = 0 ∧ T b = a)
    (f g : G → ℝ) (hg : avg univ g = 0) :
    avg univ (fun y => f (P y)*g (T y)) = 0 := by
  have hh a : avg univ (fun y => f (P y)*g (T y + a)) =
      avg univ (fun y => f (P y)*g (T y)) := by
    obtain ⟨b,hb,rfl⟩ := h a
    simpa only [P.map_add,T.map_add,hb,add_zero] using
      shifted b (fun y => f (P y)*g (T y))
  have ht := avg.commute univ univ (fun a y => f (P y)*g (T y+a))
  have hu (y) : avg univ (fun a => f (P y)*g (T y+a)) = 0 := by
    rw [avg.mul]
    simp_rw [add_comm (T y),shifted,hg,mul_zero]
  simpa only [hh,hu,avg.const univ_nonempty] using ht

end DF.Mixing
end FourTerm
