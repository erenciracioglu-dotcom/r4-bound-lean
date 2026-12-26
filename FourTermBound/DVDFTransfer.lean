module

public import FourTermBound.DVDFTravel
public import FourTermBound.DVDFInterior

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DI.Sample
namespace DF.Paths
variable {I J : Box} {n m N D q : ℕ} {a b c u ε r : ℝ}
  {L : Finset (Pt n)} {f g : Pt n → ℝ} {x y : Pt n}
  {T : Finset (Pt m)} {z w : Pt m} {V W : Slopes n m}
  {R H : Finset (Slopes n m)} {U : Fin n → ℕ}

open DG
variable {S : Progressions J.n} {A : Axes J.n} {U₀ : Fin I.n → ℕ}

variable {t t' : Pt J.n} {X Y : Pt I.n} {E : Pt I.n → ℝ}


def divisor (A : Axes m) (z : Pt m) := (z A.i).gcd (z A.j)
def Close (I : Box) (b : ℝ) (X Y : Pt I.n) :=
  ∀ i, |((X i-Y i:ℤ):ℝ)| ≤ exp (-(500*b))*I.H i

lemma Good.positive (h : Good N b A t) (hn : 0 < N) : 0 < divisor A t := by
  apply Nat.pos_of_ne_zero
  intro he
  have hd := Int.gcd_dvd_left (t A.i) (t A.j)
  unfold divisor at he
  rw [he,Nat.cast_zero,zero_dvd_iff] at hd
  exact primitive.ne h hn hd

lemma Good.transport (h : Good N b A t) (hs : Settings I J N U₀ S b) (hb : 100 ≤ b)
    (hz : A.get t ∈ DG.square N) (hc : Close I b X Y) (hm : Matches (divisor A t) X Y) :
    Move (choices J.n U₀) (choices J.n (inner (exp (-(100*b))) U₀)) t X Y := by
  have hp := (exp_pos _).trans_le (wide_parameters hs hb)
  have hn : 0 < N := by exact_mod_cast hp
  choose w hw hw' hh using fun i => solve h hn hz (hm i)
  let W : Slopes I.n J.n := fun i => A.inc (w i)
  have ht (i) : ∀ j, |(W i j:ℝ)| ≤ exp (-(100*b))*U₀ i := by
    obtain ⟨h₁,h₂⟩ := travel_bounds hs hb i (hc i)
    exact inc_cap A (w i) (le_of_mul_le_mul_right ((hh i).trans h₁) hp) ((hw' i).trans h₂)
  have hu (V : Slopes I.n J.n) := admissible (V:=V) (show exp (-(100*b)) ≤ 1 from exp_le_one_iff.mpr
    (by linarith only [hb])) ht
  refine ⟨W,?_,fun _ hv => (hu _ hv).1,fun _ hv => (hu _ hv).2⟩
  exact funext fun i => (inc_value A t (w i)).trans (hw i)

lemma edge_bound (hs : Settings I J N U₀ S b) (hb : 100 ≤ b) :
    edge (choices J.n U₀) (choices J.n (inner (exp (-(100*b))) U₀)) ≤ exp (-(50*b)) := by
  apply (inner_edge (exp_pos _).le (exp_le_one_iff.mpr (by linarith only [hb])) _ _).trans
  have ht : (J.n:ℝ)*I.n ≤ exp (50*b) := by
    rw [hs.dim,Nat.cast_ofNat]
    linarith only [hs.ambient.2,add_one_le_exp (50*b),hb]
  apply (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith

end DF.Paths
end FourTerm
