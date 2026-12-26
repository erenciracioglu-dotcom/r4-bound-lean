module

public import FourTermBound.DVDEChart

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

open DH Smoothing
variable {G : Law d 1} {E A K p e f M N : Vec d}

lemma Times.vanish (hu : Times 1 u) (hr : |u| < 1) : u = 0 := by
  obtain ⟨z,rfl⟩ := hu
  rw [Nat.cast_one,one_mul] at hr ⊢
  have hh : |z| < 1 := by exact_mod_cast hr
  rw [abs_lt] at hh
  have : z = 0 := by omega
  simp [this]

lemma Whole.row (hp : Whole q p) (j : Pt d) : Times q (rowValue j p) := by
  apply Times.sum
  intro i
  rw [mul_comm]
  exact (hp i).mul (.int _)

lemma Whole.bounded_zero (hp : Whole q p) (he : Bounded p r) (hr : r < 1) :
    p = 0 :=
  funext fun i => (hp i).cast.vanish ((he i).trans_lt hr)

lemma Whole.lift {S : Finset (Pt d)} (hS : ∀ j ∈ S, smallRow j (exp b))
    (hM : Whole q M) (hm : M+f ∈ Signal.nullspace S) (hf : Bounded f r)
    (hh : d*(exp b*r) < 1) : M ∈ Signal.nullspace S ∧ f ∈ Signal.nullspace S := by
  have h₁ : M ∈ Signal.nullspace S := by
    intro j hj
    have he := hm j hj
    rw [DJ.char_add] at he
    apply (hM.row j).cast.vanish
    rw [eq_neg_of_add_eq_zero_left he,abs_neg]
    exact (row_cap (hS j hj) hf (exp_pos _).le).trans_lt hh
  refine ⟨h₁,?_⟩
  simpa only [add_sub_cancel_left] using (Signal.nullspace S).sub_mem hm h₁

lemma HasDen.plus (h : HasDen D p) (h' : HasDen D A) : HasDen D (p+A) := by
  intro i
  rw [Pi.add_apply,mul_add]
  exact (h i).add (h' i)

lemma HasDen.dq (hp : 0 < D) (z : Pt d) : HasDen D (DQ.frac D z) := by
  intro i
  unfold DQ.frac
  rw [mul_div_cancel₀ _ (by positivity : (D:ℝ) ≠ 0)]
  exact Times.int _

lemma match_change {z w : Pt d} (hd : 0 < D) (h : Matches (D*q) z w) :
    Whole q (DQ.frac D z - DQ.frac D w) := by
  intro i
  obtain ⟨u,hu⟩ := h i
  have hr : (z i:ℝ)-(w i:ℝ) = D*q*u := by exact_mod_cast hu
  refine ⟨u,?_⟩
  rw [Pi.sub_apply,DQ.frac,DQ.frac,← sub_div,hr]
  field_simp

lemma congruent {f : Pt n → Vec d} {z w : Pt n} (hf : Fractions D f)
    (hd : 0 < D) (h : Matches (D*q) z w) : Whole q (f z-f w) := by
  obtain ⟨U,hu,he⟩ := hf
  rw [hu,hu]
  exact match_change hd (he _ z w h)

end DE
end FourTerm
