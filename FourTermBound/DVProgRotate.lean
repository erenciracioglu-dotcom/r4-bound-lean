module

public import FourTermBound.DVProgProper
public import FourTermBound.DVTilePulse

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DG.Progression
open Mesh
variable {d n : ℕ} {I : Box} {b r s : ℝ}
  {V : Matrix (Fin d) (Fin I.n) ℤ} {M : Fin d → ℕ} {u v : Pt d}
  {p q : Pt (d+I.n)} {x y c : Pt I.n} {Y : Table (d+I.n)} {ω : Vec (d+I.n)}

attribute [local irreducible] npowRec

variable {Q : Quad d} {P : Tile.Pulse}

variable {W : Padded I → ℝ} {a : Padded I → Pt I.n} {f : Pt I.n → ℝ}

def total (I : Box) (V : Matrix (Fin d) (Fin I.n) ℤ) (M : Fin d → ℕ)
    (c : Pt I.n) (Q : Quad d) (W : Padded I → ℝ) :=
  ∑ v ∈ box M 1, (W (point I V c v):ℂ) * wave (Q.eval v)

def readSum (I : Box) (V : Matrix (Fin d) (Fin I.n) ℤ) (M : Fin d → ℕ)
    (c : Pt I.n) (Q : Quad d) (W : Padded I → ℝ) (P : Tile.Pulse) :=
  ∑ v ∈ box M 1, W (point I V c v) * P.read (Q.eval v)

lemma rotation (I : Box) (V : Matrix (Fin d) (Fin I.n) ℤ) (M : Fin d → ℕ)
    (c : Pt I.n) (Q : Quad d) (W : Padded I → ℝ) :
    ∃ P : Tile.Pulse, ‖total I V M c Q W‖ ≤ 2*|readSum I V M c Q W P| := by
  obtain ⟨z,hz,he⟩ := Tile.optimal (total I V M c Q W)
  have hn : ‖-z‖ ≤ 1 := by rwa [norm_neg]
  have hh : ‖total I V M c Q W‖ =
      readSum I V M c Q W (Tile.pulse hz)-readSum I V M c Q W (Tile.pulse hn) := by
    rw [← he,total,mul_sum,Complex.re_sum,readSum,readSum,← sum_sub_distrib]
    apply sum_congr rfl
    intro v _
    rw [mul_left_comm,Complex.re_ofReal_mul,← mul_sub]
    exact congrArg (fun t => W (point I V c v)*t) (Tile.turn_diff z _).symm
  have h1 := le_abs_self (readSum I V M c Q W (Tile.pulse hz))
  have h2 := neg_le_abs (readSum I V M c Q W (Tile.pulse hn))
  rcases le_total |readSum I V M c Q W (Tile.pulse hz)|
    |readSum I V M c Q W (Tile.pulse hn)| with h|h
  · exact ⟨Tile.pulse hn,by linarith only [h,hh,h1,h2]⟩
  exact ⟨Tile.pulse hz,by linarith only [h,hh,h1,h2]⟩

end DG.Progression
end FourTerm
