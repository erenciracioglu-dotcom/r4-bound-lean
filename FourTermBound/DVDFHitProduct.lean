module

public import FourTermBound.DVDFWholePeriod
public import FourTermBound.DVDFChineseAvg

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DQ
namespace DF.Residues
variable {β : Type} [DecidableEq β] {n m D q r : ℕ} {x z p o : Pt n}
  {t u s : Finset β} {i : β} {w y : β → Pt n} {L : β → ℕ} {B b : ℝ}

open DF.Fourier
variable {Z : Pt n → ℂ}

open DI.Sample DF.Translate
open scoped ComplexConjugate
variable {S : Progressions m} {A : DI.Sample.Path n m} {R : Slopes n m}

lemma System.hit_product (h : System L) (t : Finset β) (S : Progressions m)
    (A : DI.Sample.Path n m) (z : Pt n) (v : Pt m) :
    hit (period L t) S A z v = ∏ i ∈ t, hit (L i) S A z v := by
  let x := A.2 + displacement S A.1 v
  have he : (∀ i ∈ t, rems (L i) z = rems (L i) x) ↔
      rems (period L t) z = rems (period L t) x :=
    (h.recognize (w:=observation L x) (p:=x) (fun _ _ => rfl)).trans (matches_iff _ _ _)
  by_cases hh : ∀ i ∈ t, rems (L i) z = rems (L i) x
  · rw [hit,ite_eq_left (he.mp hh)]
    have hk (i) (hi : i ∈ t) : hit (L i) S A z v = (((L i)^n:ℕ):ℝ) := by
      rw [hit,ite_eq_left (hh i hi)]
    rw [prod_congr rfl hk,period,← prod_pow, Nat.cast_prod]
  rw [hit,ite_eq_right (mt he.mpr hh)]
  push Not at hh
  obtain ⟨i,hi,hne⟩ := hh
  exact (prod_eq_zero hi (by rw [hit,ite_eq_right hne])).symm

lemma System.exact_sum (h : System L) (t : Finset β) (S : Progressions m)
    (A : DI.Sample.Path n m) (z : Pt n) :
    ∑ Z ∈ spectrum n (period L t), value S A z Z =
      ∏ i ∈ t, avg (cube m (L i)) (hit (L i) S A z) := by
  rw [exact_value (h.period_pos _),← h.pieces (fun i => hit_periodic (L i) S A z)]
  exact avg.congr fun v _ => h.hit_product t S A z v

end DF.Residues
end FourTerm
