module

public import FourTermBound.DVTileChange

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DG.Tile
variable {n k d m : ℕ} {b r L s t : ℝ} {u v y z : Vec d}
  {x x' : Vec (d+d)} {p q : Pt d}

variable {W R : Vec d → ℝ} {P : Pulse}

lemma reverse (h : Bounded (u-v) r) : Bounded (v-u) r := by
  intro i
  simpa only [Pi.sub_apply,abs_sub_comm (u i)] using h i

theorem data (P : Pulse) (hb : 100 ≤ b) (hd : (d:ℝ) ≤ b)
    (h : Window W b) (hR : Tame W R b) : Data (test R P h) (4*b) where
  large := by linarith
  horiz := by push_cast; linarith
  central := by norm_num; linarith
  coeff i j l := (law_size i j l).trans (one_le_exp (by linarith))
  lip x x' a a' r hr hx hx' _ _ hxx haa := by
    have h1 := read_step P hb hd h hR hr
      (u:=fst x) (v:=fst x') (y:=snd x) (z:=snd x') (s:=a 0) (t:=a' 0)
      (fun i => hx _) (fun i => hx' _) (fun i => hxx _) (fun i => hxx _) (haa 0)
    have h2 := read_step P hb hd h hR hr
      (u:=fst x') (v:=fst x) (y:=snd x') (z:=snd x) (s:=a' 0) (t:=a 0)
      (fun i => hx' _) (fun i => hx _) (fun i => reverse hxx _)
      (fun i => reverse hxx _) (reverse haa 0)
    exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr h1,sub_le_iff_le_add.mpr h2⟩

end DG.Tile
end FourTerm
