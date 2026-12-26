module

public import FourTermBound.DVSignalPrecision
public import FourTermBound.DVLeftMetric

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Signal
open Grid DJ Shifts
variable {n k d : ℕ} {β : Type} {s : Finset β} {F : Test d k}
  {a : β → ℝ} {X : β → Vec d} {Z : β → Vec k} {z : Vec k}
  {b r ε δ η : ℝ}

variable (F : Test d k) (H : AddSubgroup (Vec k))


def shifted (x : Vec d) (z : Vec k) (t : H) := F.F x (z+t)

lemma bounded_shift (x : Vec d) (z : Vec k) : Shifts.bounded (shifted F H x z) := by
  refine ⟨1,fun t => ?_⟩
  obtain ⟨hl,hu⟩ := F.cap x (z+(t:Vec k))
  exact (abs_of_nonneg hl).trans_le hu

def projected : Test d k where
  G := F.G
  F x z := mean (shifted F H x z)
  cap x z := ⟨lower (bounded_shift F H x z) (fun _ => (F.cap _ _).1),
    upper (bounded_shift F H x z) (fun _ => (F.cap _ _).2)⟩
  invariant x z p q := by
    apply congrArg Shifts.mean
    ext t
    rw [shifted,shifted]
    convert F.invariant x (z+(t:Vec k)) p q using 2
    abel

lemma invisible {v : Vec k} (hv : v ∈ H) (x : Vec d) (z : Vec k) :
    (projected F H).F x (z+v) = (projected F H).F x z := by
  refine Eq.trans ?_ (Shifts.translate (bounded_shift F H x z) ⟨v,hv⟩)
  apply congrArg Shifts.mean
  ext t
  change F.F x (z+v+(t:Vec k)) = F.F x (z+((t:Vec k)+v))
  rw [add_assoc,add_comm v]

lemma projected_same {x y : Vec d × Vec k} (he : equivalent F H x y) :
    (projected F H).read x = (projected F H).read y := by
  obtain ⟨v,hv,hh⟩ := he
  refine Eq.trans (Shifts.translate (bounded_shift F H x.1 x.2) ⟨v,hv⟩).symm ?_
  apply congrArg Shifts.mean
  exact funext fun r => hh r

end Signal
end FourTerm
