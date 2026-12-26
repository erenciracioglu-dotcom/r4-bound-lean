module

public import FourTermBound.DVMeshGauge
public import FourTermBound.DVMeshRamp
public import FourTermBound.DVMeshPrice
public import FourTermBound.DVTilePhase

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DG.Mesh

variable {n k l : ℕ} {Y A Z : Table n} {L ω x y z : Vec n}
  {i j : Fin n} {s t r b : ℝ} {p q : Pt n}

attribute [local irreducible] npowRec

def cut (L : Vec n) (Y : Table n) (b : ℝ) (x : Vec n) :=
  ramp b (gauge L (place Y x))

lemma on_cut (hL : ∀ i, 0 < L i) (b : ℝ) (hx : Scale L (place Y x) 1) :
    cut L Y b x = 1 := ramp_full b ((gauge_le hL zero_le_one).mpr hx)

lemma cut_support (hL : ∀ i, 0 < L i) (hx : cut L Y b x ≠ 0) :
    Scale L (place Y x) (1+slack b) :=
  (gauge_le hL (add_nonneg zero_le_one (slack_pos _).le)).mp (ramp_support hx)

lemma cut_unique (hL : ∀ i, 0 < L i) (hh : Short Y L)
    (hp : cut L Y b (x-asReal p) ≠ 0) (hq : cut L Y b (x-asReal q) ≠ 0) :
    p = q := by
  have ht := (cut_support hL hq).sub (cut_support hL hp)
  rw [← map_sub,sub_sub_sub_cancel_left,show asReal p-asReal q = asReal (p-q)
    by ext i; simp [asReal],place_int] at ht
  exact sub_eq_zero.mp (hh _ (ht.mono hL (by linarith only [slack_le b])))

lemma Full.support (h : Full A L Y ω (depth b)) (hb : 100 ≤ b)
    (hn : (n:ℝ) ≤ b^126) (hx : cut L (Y*A) b x ≠ 0) :
    Bounded x (exp (b^185/2)) := by
  have ht := h.in_bound hb hn (cut_support h.scale hx)
    (add_nonneg zero_le_one (slack_pos _).le)
  rw [index_place h.joint] at ht
  intro i
  apply (ht i).trans
  have he : 1+slack b ≤ exp (b^140) := by
    linarith only [slack_le b,one_le_pow₀ (show 1 ≤ b by linarith only [hb]) (n:=140),
      add_one_le_exp (b^140)]
  apply (mul_le_mul_of_nonneg_left he (exp_pos (b^140)).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [step hb (by decide : 140 < 185),
    one_le_pow₀ (show 1 ≤ b by linarith only [hb]) (n:=140)]

lemma Full.window (h : Full A L Y ω (depth b)) (hb : 100 ≤ b)
    (hn : (n:ℝ) ≤ b^126) (hA : |vol A| ≤ exp (b^175) * ∏ j, L j) :
    Tile.Window (cut L (Y*A) b) (b^185) := by
  have hp : 0 ≤ b := by linarith only [hb]
  refine ⟨fun x => ramp_cap _ _,fun x hx i => ?_,fun x y r hr hz => ?_,fun _ _ _ =>
    cut_unique h.scale h.tight⟩
  · exact (h.support hb hn hx i).trans (exp_monotone (half_le_self (by positivity)))
  have ht := h.out_bound hb hn hA hz hr
  rw [map_sub] at ht
  apply (ramp_lip b (by positivity) (distance h.scale (by positivity) ht)).trans
  rw [← mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_right _ hr
  apply exp_monotone
  linarith only [step hb (by decide : 180 < 185),step hb (by decide : 178 < 185),pow_nonneg hp 185]

end DG.Mesh
end FourTerm
