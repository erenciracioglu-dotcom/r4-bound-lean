module

public import FourTermBound.DVObserve

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local
namespace Smoothing
variable {a n l d m k j : ℕ} {x v c M ε : ℝ}

def jointTerm (W : Vec j → Vec d → ℝ) (D : Fin k → Vec d) (H : Fin a → Pt d)
    (S : Vec a) (R : Blocks n a l) (V : Progressions n) (F : Test m k)
    (G : Joint j n m k) (q : ℕ) (r : Pt j) (t : Pt d) (x v : ℝ)
    (b : Vec d) (i : Pt j) (y : Vec j) (c : ℝ) : ℝ :=
  before (block b v) (Matches q i r ∧ Matches q (integers b) t) (W y (arg b v)) c
    (R.observe V S (linear H (integers b)) (fun u => G.atXY F i u (action D (integers b))))
    (allowance x) (reserve x)

variable {W : Vec j → Vec d → ℝ} {D : Fin k → Vec d} {H : Fin a → Pt d}
    {S : Vec a} {R : Blocks n a l} {V : Progressions n} {F : Test m k}
    {G : Joint j n m k} {q : ℕ} {r : Pt j} {t : Pt d} {i : Pt j} {y : Vec j} {b : Vec d}

lemma joint_cap (hs : ∀ i, 0 < S i) (hw : MaskBounds W (earlyLip x))
    (hm : 0 ≤ M) (hl : ∀ z, R.loads V S z ≤ M) (hc : c ≤ 1) :
    jointTerm W D H S R V F G q r t x v b i y c ≤ M := by
  unfold jointTerm before
  split
  · apply le_trans (sub_le_self _ (show 0 ≤ reserve x from (exp_pos _).le))
    split
    · have hz := Blocks.observe_cap (φ:=fun u => G.atXY F i u (action D (integers b)))
        hs (hl (linear H (integers b))) (fun u _ => F.cap _ _)
      apply le_trans _ (mul_le_of_le_one_left hm (hw.cap y (arg b v)).2)
      apply mul_le_mul_of_nonneg_left _ (hw.cap _ _).1
      exact (sub_le_self _ (show 0 ≤ allowance x from (exp_pos _).le)).trans
        ((mul_le_of_le_one_left hz.1 hc).trans hz.2)
    · exact hm
  · exact hm

lemma joint_skip (h : ¬Matches q i r) : jointTerm W D H S R V F G q r t x v b i y c ≤ 0 := by
  simp only [jointTerm,before,h,false_and,ite_false]
  split
  · exact sub_nonpos.mpr (exp_pos _).le
  · exact le_rfl

lemma joint_below (hs : ∀ i, 0 < S i) (hw : MaskBounds W (earlyLip x))
    (ha : 0 < jointTerm W D H S R V F G q r t x v b i y c) : 0 < c := by
  by_contra! he
  apply not_le_of_gt ha
  unfold jointTerm before
  split
  · apply le_trans (sub_le_self _ (show 0 ≤ reserve x from (exp_pos _).le))
    split
    · apply mul_nonpos_of_nonneg_of_nonpos (hw.cap _ _).1
      exact (sub_le_self _ (show 0 ≤ allowance x from (exp_pos _).le)).trans
        (mul_nonpos_of_nonpos_of_nonneg he (Blocks.observe_nonneg hs (fun _ _ => (F.cap _ _).1)))
    · exact le_rfl
  · exact le_rfl

lemma joint_transfer (hs : ∀ i, 0 < S i) (hw : MaskBounds W (earlyLip x))
    (hl : ∀ z, R.loads V S z ≤ M) (hc : |c| ≤ 1)
    (he : 0 ≤ ε) (hm : 0 ≤ M) (hr : Matches q i r)
    {A : Orbit n m k} {Z : Vec k}
    (h : ∀ u ∈ V.support, ∀ w, |G.atXY F i u w - A.translate F u (Z+w)| ≤ ε) :
    jointTerm W D H S R V F G q r t x v b i y c - ε*M ≤
    separatedTerm W D H S (R.sample V F A) q t x v b y Z c := by
  have hp := Blocks.observe_err hs (hl (linear H (integers b))) he
    (φ:=fun u => G.atXY F i u (action D (integers b)))
    (ψ:=fun u => A.translate F u (Z+action D (integers b)))
    (fun u hu => h u hu _)
  rw [Blocks.observe_profile,abs_sub_comm] at hp
  have hw' := hw.cap y (arg b v)
  have h₁ := mul_le_mul_of_nonneg_left (signed hc hp) hw'.1
  have h₂ := mul_le_of_le_one_left (mul_nonneg he hm) hw'.2
  simp only [jointTerm,separatedTerm,before,hr,true_and]
  split
  · split
    · linarith only [h₁,h₂]
    · exact sub_le_self _ (mul_nonneg he hm)
  · exact sub_le_self _ (mul_nonneg he hm)

end Smoothing
end FourTerm
