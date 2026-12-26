module

public import FourTermBound.DVDMTranslate
public import FourTermBound.DVReindex

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
open Grid Local Fourier
variable {I : Box} {d n : ℕ} {U : Fiber I d} {b : ℝ}

lemma tensor {α β : Type} (s : Finset α) (t : Finset β) (f : α → ℂ) (g : β → ℂ) :
    cavg (s ×ˢ t) (fun y => f y.1 * g y.2) = cavg s f * cavg t g := by
  simp only [cavg,sum_product,← mul_sum,← sum_mul,card_product,Nat.cast_mul,
    Complex.ofReal_mul,div_mul_div_comm]

lemma independent (h : Quality U b) {u : Pt d} (hu : smallRow u (exp (b^5)))
    {f : Pt I.n → ℝ} (hf : Affine f) :
    ‖cavg I.sites (fun i => character u (value U.C i) * wave (f i)) -
      cavg (I.sites ×ˢ I.sites)
        (fun y => character u (value U.C y.1) * wave (f y.2))‖ ≤ 2 * exp (-(b^9)) := by
  rw [tensor I.sites I.sites (fun i => character u (value U.C i)) (fun j => wave (f j))]
  by_cases hv : Visible U.W u
  · apply (norm_sub_le _ _).trans
    rw [two_mul,norm_mul]
    exact add_le_add (site h hu hv hf) ((mul_le_of_le_one_right (norm_nonneg _)
      (cavg.norm_le I.present (fun _ _ => (wave.norm _).le))).trans (plain h hu hv))
  have he (i : Pt I.n) := invisible (U:=U) hv (h.inside i)
  simp only [he,one_mul,cavg.const I.present, sub_self,norm_zero]
  positivity

lemma char_split (u : Pt (d+n)) (v : Vec d) (z : Vec n) :
    character u (Fin.append v z) =
      character (fun i => u (Fin.castAdd n i)) v * wave (rowValue (fun j => u (Fin.natAdd d j)) z) := by
  simp only [character,rowValue,Fin.sum_univ_add,Fin.append_left,Fin.append_right,wave.add]

theorem separate (h : Quality U b) {F : Vec (d+n) → ℝ} (hF : Smooth F b)
    {Y : Pt I.n → Vec n} (hY : ∀ j, Affine fun i => Y i j) :
    |avg I.sites (fun i => F (Fin.append (value U.C i) (Y i))) -
      avg (I.sites ×ˢ I.sites) (fun y => F (Fin.append (value U.C y.1) (Y y.2)))| ≤
        exp (-(b^3)) := by
  apply compare hF h.large I.present (I.present.product I.present)
  intro u hu
  simp_rw [char_split]
  exact independent h (u:=fun i => u (Fin.castAdd n i)) (fun i => hu _) <|
    Affine.sum univ _ fun j => (hY j).mul_left _

end DM
end FourTerm
