module

public import FourTermBound.DVDCGrid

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

variable {h : G} {R η v p : ℝ}

def togetherAt (f : G → ℝ) (h : G) (x : G) := f x*f (x+h)

def blend (d : Bool) (g : G → ℝ) (x : G) := if d then 3/4 + g x/4 else g x

def tile (q : ℕ) (g : G → ℝ) := rect q (fun x y => g (x+y))

omit [Fintype G] in
lemma square_shift (d : Bool) (f : G → ℝ) (z h x : G) :
    square d (f (z+x)) (f (z+h+x)) = blend d (togetherAt f h) (z+x) := by
  rw [square,blend,togetherAt,add_right_comm z h x]

lemma shift_roots (q : ℕ) (f : G → ℝ) (d : Bool) (X Y : Fin q → G) :
    energy d (corner f X Y) =
      av (fun h => av (fun z => ∏ i : Cells q,
        blend d (togetherAt f h) (z + (X i.1+Y i.2)))) := by
  rw [energy,av_swap (fun h z => ∏ i : Cells q,
    blend d (togetherAt f h) (z + (X i.1+Y i.2)))]
  apply av_congr
  intro z
  rw [← av_map (Equiv.addLeft z).bijective]
  simp only [corner,Equiv.coe_addLeft,square_shift]

lemma move_corner (q : ℕ) (g : G → ℝ) (z : G) :
    rect q (fun x y => g (z+(x+y))) = tile q g := by
  have he := shift_grid q (fun a : G × G => g (a.1+a.2)) z 0
  simpa only [zero_add,add_assoc,tile] using he

lemma grid_average (q : ℕ) (d : Bool) (f : G → ℝ) :
    grid q d f = av (fun h => tile q (blend d (togetherAt f h))) := by
  unfold grid
  simp_rw [shift_roots]
  rw [av_flip]
  apply av_congr
  intro h
  rw [av_flip]
  exact (av_congr (fun z => move_corner q (blend d (togetherAt f h)) z)).trans (av_const _)

end DC
end FourTerm
