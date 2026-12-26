module

public import FourTermBound.DVDirectionEntry

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI.Sample
variable {I J : Box} {n m N : ℕ} {f : Pt I.n → ℝ} {a c b t : ℝ}

variable {U : Fin I.n → ℕ}

lemma slope_event (P : Slopes I.n m → Prop) :
    (rule I m U).prob (fun p => P p.1) =
      (((choices m U).filter P).card:ℝ) / (choices m U).card := by
  rw [Rule.prob,path_avg]
  refine (avg.congr (g:=fun V => if P V then 1 else 0)
    (fun _ _ => avg.const ⟨_,I.origin⟩ _)).trans ?_
  rw [avg,← sum_filter P (fun _ => (1:ℝ)),sum_const,nsmul_eq_mul,mul_one]

def violates (l : Pt m × Pt m) (p : Path n m) :=
  l.1 ≠ l.2 ∧ motion p.1 l.1 = motion p.1 l.2

lemma collision (i : Fin I.n) (l : Pt m × Pt m) :
    (rule I m U).prob (violates l) ≤ 1/(2*(U i:ℝ)+1) := by
  by_cases h : l.1 = l.2
  · apply (Rule.cap _ (le_refl (0:ℝ)) (fun p _ => ?_)).trans (by positivity)
    simp [violates,h]
  have he := Rule.prob_mono (Q:=rule I m U) (P:=violates l)
    (R:=fun p => motion p.1 l.1 = motion p.1 l.2) (fun _ _ hh => hh.2)
  apply he.trans
  rw [slope_event (I:=I) (U:=U) (m:=m) (fun V => motion V l.1 = motion V l.2)]
  have hp : 0 < ((choices m U).card:ℝ) := by
    exact_mod_cast card_pos.mpr ⟨_,stopped m U⟩
  rw [div_le_div_iff₀ hp (by positivity),one_mul]
  have ht := Nat.cast_le (α:=ℝ) |>.mpr (off_diagonal i h U)
  push_cast at ht
  convert ht using 5

theorem singular (i : Fin I.n) (J : Box) :
    (rule I J.n U).prob (fun p => ¬ Set.InjOn (site p) J.sites) ≤
      (J.sites.card:ℝ)^2/(2*(U i:ℝ)+1) := by
  apply (Rule.union_bound (s:=J.sites ×ˢ J.sites) violates ?_).trans
  · apply (sum_le_sum (fun l _ => collision i l)).trans
    rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,sq,mul_one_div]
  intro p _ h
  by_contra! he
  apply h
  intro y hy z hz hv
  by_contra hn
  exact he (y,z) (mem_product.mpr ⟨hy,hz⟩) ⟨hn,add_left_cancel hv⟩

end DI.Sample
end FourTerm
