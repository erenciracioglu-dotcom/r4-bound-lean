module

public import FourTermBound.DVModEmpty
public import FourTermBound.DVEvents

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Rule

def flat (α : Type) [Fintype α] [Nonempty α] : Rule α :=
  uniform univ univ_nonempty

variable {α β : Type} [Fintype α] [Fintype β]

theorem flat_eq [Nonempty α] (g : α → ℝ) : (flat α).apply g = avg univ g :=
  uniform_apply _ _ _

theorem shift [AddGroup α] (a : α) (f : α → ℝ) :
    avg univ (fun x => f (x+a)) = avg univ f := by
  rw [avg,avg,Fintype.sum_equiv (Equiv.addRight a) (fun x => f (x+a)) f (fun _ => rfl)]

variable [AddGroup α] [AddGroup β]

theorem onto {T : α → β} (h : ∀ x y, T (x+y) = T x + T y) (hs : Function.Surjective T)
    (f : β → ℝ) : avg univ (fun x => f (T x)) = avg univ f := by
  have he (b : β) : avg univ (fun x => f (T x+b)) = avg univ (fun x => f (T x)) := by
    obtain ⟨y,rfl⟩ := hs b
    simp_rw [← h]
    exact shift y (fun x => f (T x))
  rw [← avg.const (s:=univ (α:=β)) univ_nonempty (avg _ (fun x => f (T x)))]
  refine (avg.congr (s:=univ) (g:=fun b => avg univ (fun x => f (T x+b)))
    (fun b _ => (he b).symm)).trans ?_
  rw [avg.commute]
  have hx (x : α) : avg univ (fun y => f (T x+y)) = avg univ f := by
    rw [avg,avg,Fintype.sum_equiv (Equiv.addLeft (T x)) (fun y => f (T x+y)) f (fun _ => rfl)]
  simp_rw [hx,avg.const univ_nonempty]

theorem flat_onto {T : α → β} (h : ∀ x y, T (x+y) = T x + T y)
    (hs : Function.Surjective T) (f : β → Prop) :
    (flat α).prob (fun i => f (T i)) = (flat β).prob f := by
  rw [prob,prob,flat_eq,flat_eq]
  exact onto h hs (fun j => if f j then 1 else 0)

theorem flat_point (a : α) :
    (flat α).prob (fun x => x = a) = 1/(Fintype.card α:ℝ) := by
  rw [prob,flat_eq,avg,card_univ]
  simp

end Rule
end FourTerm
