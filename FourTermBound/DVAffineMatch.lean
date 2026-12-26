module

public import FourTermBound.DVQuotientPhase
public import FourTermBound.DVWeightedSmooth
public import FourTermBound.DVDMSeparate

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
open Grid Local Fourier
variable {I : Box} {d n q : ℕ} {U : Fiber I d} {b : ℝ}

lemma quotient_add (q : ℕ) (x y : Vec d) :
    quotient q (x+y) = quotient q x + quotient q y := by
  funext i
  simp [quotient,add_div]

lemma quotient_inside {W : Kernel d} {z : Vec d} (hz : W.mem z) (q : ℕ) :
    W.mem (quotient q z) := by
  intro i
  have hh := hz i
  simp only [rowValue,quotient,← mul_div_assoc,← Finset.sum_div] at hh ⊢
  rw [hh,zero_div]

theorem affine_match (h : Quality U (b^2)) (hb : 100 ≤ b) (hn : (I.n:ℝ) ≤ b)
    (hp : 0 < q) (hs : (q:ℝ) ≤ exp b)
    {Y : Pt I.n → Vec n} (hY : ∀ j, Affine fun i => Y i j)
    {z z' : Vec d} (hz : U.W.mem z) (hz' : U.W.mem z') :
    matched I.sites (fun _ => 1)
      (fun i => Fin.append (quotient q (value U.C i+z)) (Y i))
      (fun i => Fin.append (quotient q (value U.C i+z')) (Y i)) b := by
  intro u hu
  let a : Pt d := fun i => u (Fin.castAdd n i)
  let c : Pt n := fun i => u (Fin.natAdd d i)
  let f (i : Pt I.n) := rowValue c (Y i)
  have hf : Affine f := Affine.sum univ _ fun j => (hY j).mul_left _
  let g (i : Pt I.n) := Fourier.character a (quotient q (value U.C i)) * wave (f i)
  have he (z : Vec d) :
      cavg I.sites (fun i => (1:ℂ) * Fourier.character u
          (Fin.append (quotient q (value U.C i+z)) (Y i))) =
      cavg I.sites g * Fourier.character a (quotient q z) := by
    rw [← cavg.mul_right]
    apply cavg.congr
    intro i _
    rw [one_mul,char_split,quotient_add,drift,mul_right_comm]
  rw [he,he]
  by_cases hv : Visible U.W a
  · have ht : ‖cavg I.sites g‖ ≤ exp (-(b^9)) :=
      site_quotient h hb hn hp hs (fun i => hu _) hv hf
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul,Fourier.character,Fourier.character,wave.norm,wave.norm,
      mul_one,two_mul]
    exact add_le_add ht ht
  rw [invisible (U:=U) hv (quotient_inside hz q),invisible (U:=U) hv (quotient_inside hz' q),
    sub_self,norm_zero]
  positivity

end DM
end FourTerm
