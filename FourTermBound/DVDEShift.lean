module

public import FourTermBound.DVDENear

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

variable {z w : Pt I.n}

lemma NearGrid.distance (hx : NearGrid I D R x) (hd : 0 < D)
    (he : ∀ i, (D:ℤ) ∣ z i - w i) (hh : ∀ i, |(z i:ℝ) - w i| ≤ a * I.H i) :
    ‖wave (form c x z) - wave (form c x w)‖ ≤ 8*(I.n*(R*a)) := by
  choose s hs using hx
  choose v hv using he
  have hp : (D:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  let m : ℤ := ∑ i, s i * v i
  have heq : form c x z - (form c x w + m) =
      ∑ i, (x i - (s i:ℝ)/D)*((z i:ℝ)-w i) := by
    rw [← sub_sub,form,form,add_sub_add_left_eq_sub]
    simp only [m,Int.cast_sum,Int.cast_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    have ht : (z i:ℝ) - w i = D * (v i:ℝ) := by exact_mod_cast hv i
    rw [← mul_sub,ht]
    field_simp
  have ha := wave.variation (form c x z) (form c x w + m)
  rw [wave.add,wave.integer,mul_one,heq] at ha
  apply ha.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (abs_sum_le_sum_abs _ _).trans
  have bound (i : Fin I.n) :
      |(x i - (s i:ℝ)/D)*((z i:ℝ)-w i)| ≤ R*a := by
    have hpos : (0:ℝ) < I.H i := by exact_mod_cast I.pos i
    have hn : 0 ≤ a := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hh i)) hpos
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left (hh i) (abs_nonneg _)).trans
    rw [mul_comm a,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hs i) hn
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun i _ => bound i)

/-- Compare the equal-length portions of two classes at a finer modulus. -/
structure Siblings (V W : Progressions n) (D : ℕ) : Prop where
  pos : 0 < D
  dvd : D ∣ V.step
  step : V.step = W.step
  len : V.len = W.len
  same : ∀ i, (D:ℤ) ∣ V.base i-W.base i
  close : ∀ i, |(V.base i:ℝ)-W.base i| ≤ V.step

def phase (V : Progressions n) (c : ℝ) (x : Vec n) :=
  cavg V.support fun z => wave (form c x z)

lemma Siblings.bound (h : Siblings V W D) (hx : NearGrid I D R x)
    (hl : ∀ i, (V.step:ℝ) ≤ a * I.H i) :
    ‖phase V c x - phase W c x‖ ≤ 8*(I.n*(R*a)) := by
  have he : V.box.sites = W.box.sites := by
    simp only [Box.sites,Progressions.box,h.len]
  rw [phase,phase,V.average,W.average,he]
  apply cavg.dist ⟨_,W.box.origin⟩
  intro y _
  apply hx.distance h.pos
  · intro i
    simp only [Progressions.point,h.step,add_sub_add_right_eq_sub]
    exact h.same i
  · intro i
    simp only [Progressions.point,h.step,Int.cast_add,add_sub_add_right_eq_sub]
    exact (h.close i).trans (hl i)

end DE
end FourTerm
