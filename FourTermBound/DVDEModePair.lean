module

public import FourTermBound.DVDEModeDD
public import FourTermBound.DVDEResponse

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

open DJ
variable {F : Test d k} {g : Orbit n d k} {j : Pt k} {T : Vec d → ℂ}
  {P P' : Progressions n}

open DD DH
open DH.ScalarPartner

variable {w z : Pt n} {l l' : Pt d}

def adjusted (G : Law d k) (g : Orbit n d k) (z : Pt n) (p : Pt d) :=
  g.Z z - G.cross (g.X z) (asReal p)

lemma row_sub (j : Pt k) (u v : Vec k) : rowValue j (u-v) = rowValue j u-rowValue j v := by
  simp only [rowValue,Pi.sub_apply,mul_sub,sum_sub_distrib]

lemma after_row (G : Law d k) (g : Orbit n d k) (j : Pt k) (z : Pt n) (l : Pt d) :
    rowValue j (adjusted G g z l) =
      Pieces.reduced (projectedLaw G j) g.X (center g j) z (asReal l) := by
  rw [adjusted,row_sub,Pieces.reduced,projected_cross]
  rfl

lemma at_mode (ht : DJ.Mode F b j T) (g : Orbit n d k) (z : Pt n) (l : Pt d) :
    modeValue g j T z =
    T (g.X z - asReal l) * wave (rowValue j (adjusted F.G g z l)) := by
  rw [modeValue,after_row,Pieces.reduced,sub_eq_add_neg (center g j z),add_comm (center g j z),
    wave.add,← mul_assoc,(Split.cov ht).at_lift]
  rfl

lemma pair_mode (ht : DJ.Mode F b j T) (hr : 0 ≤ r) (hr' : r ≤ 1/4)
    (hl : Bounded (g.X w-asReal l) 1)
    (hx : Bounded ((g.X z-asReal l')-(g.X w-asReal l)) r)
    (hz : ModSmall 1 a (rowValue j (adjusted F.G g z l' - adjusted F.G g w l))) :
    ‖modeValue g j T z - modeValue g j T w‖ ≤ exp b*r + 8*a := by
  let Y := g.X w - asReal l
  let X := g.X z - asReal l'
  let A := rowValue j (adjusted F.G g z l')
  let B := rowValue j (adjusted F.G g w l)
  have hY : Bounded Y 3 := fun i => (hl i).trans (by norm_num)
  have hX : Bounded X 3 := by
    intro i
    have hv : |X i-Y i| ≤ r := hx i
    have hu : |Y i| ≤ 1 := hl i
    linarith only [hv,hu,hr',abs_sub_abs_le_abs_sub (X i) (Y i)]
  rw [row_sub] at hz
  have hh : ‖wave A - wave B‖ ≤ 8*a := by
    have he : wave A - wave B = (wave (A-B)-1)*wave B := by
      rw [sub_mul,← wave.add,sub_add_cancel,one_mul]
    rw [he,norm_mul,wave.norm,mul_one]
    exact hz.strip
  rw [at_mode ht _ _ l',at_mode ht _ _ l]
  change ‖T X * wave A - T Y * wave B‖ ≤ _
  rw [show T X * wave A - T Y * wave B =
    (T X-T Y)*wave A+T Y*(wave A-wave B) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,wave.norm,mul_one]
  exact add_le_add (ht.lip _ _ _ hr hX hY hx)
    ((mul_le_of_le_one_left (norm_nonneg _) (ht.cap _)).trans hh)

end DE
end FourTerm
