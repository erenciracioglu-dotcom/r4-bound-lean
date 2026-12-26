module

public import FourTermBound.DVDCRectangle
public import FourTermBound.DVDCSquares
public import Mathlib.Algebra.Group.Prod

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
variable {G : Type} [AddCommGroup G] [Fintype G] {q : ℕ} {c ε : ℝ}
  {a b f g : G → ℝ} {d : Bool} {T : G × G ≃+ G × G}

def table (q : ℕ) (H : G × G → ℝ) (X Y : Fin q → G) :=
  ∏ i : Cells q, H (X i.1,Y i.2)

omit [AddCommGroup G] in
lemma remap {α : Type} [Fintype α] [DecidableEq α] {U : G → G} (h : Function.Injective U)
    (F : (α → G) → ℝ) : av (fun X : α → G => F (fun i => U (X i))) = av F :=
  av_inj (T:=fun (X : α → G) i => U (X i)) (fun _ _ he => funext fun i => h (congrFun he i)) F

lemma shift_grid (q : ℕ) (H : G × G → ℝ) (x y : G) :
    rect q (fun a b => H (x+a,y+b)) = rect q (fun a b => H (a,b)) := by
  let P := fun X Y : Fin q → G => table q H X Y
  have he (X : Fin q → G) := remap (U:=(y+·)) (fun _ _ => add_left_cancel) (P X)
  change av (fun X : Fin q → G => av (fun Y : Fin q → G =>
    P (fun i => x + X i) (fun j => y + Y j))) = _
  simp_rw [he]
  exact remap (U:=(x+·)) (fun _ _ => add_left_cancel) (fun X => av (P X))

theorem add_roots (q : ℕ) (T : G × G ≃+ G × G) (H : G × G → ℝ) :
    rect q (fun a b => H (T (a,b))) =
      av (fun X : Fin q → G => av (fun Y : Fin q → G => av (fun z =>
        ∏ i : Cells q, H (z + T (X i.1,Y i.2))))) := by
  rw [av_flip]
  refine (av_const (α:=G × G) _).symm.trans (av_congr fun z => ?_)
  obtain ⟨⟨x,y⟩,rfl⟩ := T.surjective z
  simp only [← map_add,Prod.mk_add_mk]
  exact (shift_grid q (fun r => H (T r)) x y).symm

def corner (f : G → ℝ) (X Y : Fin q → G) (z : G) (i : Cells q) :=
  f (z + (X i.1 + Y i.2))

def grid (q : ℕ) (d : Bool) (f : G → ℝ) :=
  av (fun X : Fin q → G => av (fun Y : Fin q → G => energy d (corner f X Y)))

def array (U : G × G →+ G) (f : G → ℝ) (X Y : Fin q → G) (z : G) (i : Cells q) :=
  f (z + U (X i.1,Y i.2))

structure Separated (U : G × G →+ G) : Prop where
  left : Function.Injective (fun x => U (x,0))
  right : Function.Injective (fun y => U (0,y))

lemma Separated.energy {U : G × G →+ G} (h : Separated U) (q : ℕ) (d : Bool) (f : G → ℝ) :
    av (fun X : Fin q → G => av (fun Y : Fin q → G =>
      DC.energy d (array U f X Y))) = grid q d f := by
  let P := fun X Y : Fin q → G => DC.energy d (corner f X Y)
  have he (X Y : Fin q → G) : array U f X Y =
      corner f (fun i => U (X i,0)) (fun j => U (0,Y j)) := by
    funext z i
    simp only [array,corner,← map_add,Prod.mk_add_mk,add_zero,zero_add]
  simp_rw [he]
  let l (x : G) := U (x,0)
  let r (x : G) := U (0,x)
  have hh (X : Fin q → G) :
      av (fun Y : Fin q → G => P X (fun i => r (Y i))) = av (P X) :=
    remap (U:=r) h.right (P X)
  change av (fun X : Fin q → G => av (fun Y : Fin q → G =>
    P (fun i => l (X i)) (fun j => r (Y j)))) = _
  simp_rw [hh]
  exact remap (U:=l) h.left (fun X => av (P X))

end DC
end FourTerm
