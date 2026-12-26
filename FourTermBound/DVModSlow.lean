module

public import FourTermBound.DVSlow

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DK
open Grid Smoothing

variable {I : Box} {x y : Pt I.n} {R ε : ℝ} {Q : Quad I.n} {p : ℕ}
    {A : Fin I.n → Pt I.n} {q : ℤ}

/-- Modulo p times the absolute denominator of the section, the rational part
of the phase, divided by the signed section denominator, is constant mod one. -/
lemma intval_shift (A : Fin I.n → Pt I.n) (hp : 0 < p) (hq : q ≠ 0)
    (h : Matches (p*q.natAbs) x y) :
    ∃ m : ℤ, ((intval A x:ℝ)/p - (intval A y:ℝ)/p)/q = m := by
  have ha := raw_shift A h
  rw [Nat.cast_mul,Int.natCast_natAbs] at ha
  have hd : (p:ℤ)*q ∣ intval A x - intval A y :=
    dvd_trans (mul_dvd_mul_left _ ((dvd_abs q q).mpr (dvd_refl _))) ha
  obtain ⟨m,hm⟩ := hd
  refine ⟨m,?_⟩
  have he : (intval A x:ℝ)-intval A y = (p:ℝ)*q*m := by exact_mod_cast hm
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq
  rw [← sub_div,he]
  field_simp

def phError (n : ℕ) (R ε : ℝ) := ε + (n:ℝ)^2*(2*(2*ε)*R)

lemma Approx.mod_change (h : Approx I Q R p A) (hq : q ≠ 0)
    (hx : x ∈ I.sites) (hy : y ∈ I.sites)
    (hd : ∀ i, |(x i:ℝ)-y i| ≤ (2*ε)*I.H i)
    (hr : Matches (p*q.natAbs) x y)
    (hl : ∃ z : ℤ, |(linearForm Q.l x - linearForm Q.l y)/q-z| ≤ ε) :
    ∃ u : ℤ, |(Q.eval x-Q.eval y)/q-u| ≤ phError I.n R ε := by
  obtain ⟨m,hm⟩ := intval_shift A h.pos hq hr
  obtain ⟨z,hz⟩ := hl
  have hh : 1 ≤ |(q:ℝ)| := by exact_mod_cast Int.one_le_abs hq
  have h₁ := slow_change (F:=remainder Q p A) h.close hx hy hd
  refine ⟨z+m,?_⟩
  rw [full_eval Q x p A,full_eval Q y p A,Int.cast_add,← hm]
  let r := eval₂ (remainder Q p A) x - eval₂ (remainder Q p A) y
  apply le_trans (b:=|(linearForm Q.l x-linearForm Q.l y)/q-z + r/q|)
  · exact le_of_eq (congrArg abs (by unfold r; ring))
  apply (abs_add_le _ _).trans
  apply add_le_add hz
  rw [abs_div]
  exact (div_le_self (abs_nonneg _) hh).trans h₁

lemma mod_mul {z M V : ℝ} (hz : ∃ u : ℤ, |z-u| ≤ M) {v : ℤ} (hv : |(v:ℝ)| ≤ V) :
    ∃ m : ℤ, |(v:ℝ)*z-m| ≤ V*M := by
  obtain ⟨u,hu⟩ := hz
  refine ⟨v*u,?_⟩
  rw [Int.cast_mul,← mul_sub,abs_mul]
  exact mul_le_mul hv hu (abs_nonneg _) ((abs_nonneg _).trans hv)

end DK
end FourTerm
