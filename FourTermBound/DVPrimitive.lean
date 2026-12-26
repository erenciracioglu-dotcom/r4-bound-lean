module

public import FourTermBound.DVPairChoice

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace CY
open DQ
variable {j s n a d k m p e q : ℕ} {D : System j s n a d k} {W : Inverse D}

def Independent (p : ℕ) (V : Fin n → Pt m) :=
  ∀ c, Matches p (combine V c) 0 → Matches p c 0

lemma pairing_axis (i : Fin m) (x : Pt m) : pairing (axis i) x = x i := by
  simp [pairing,axis,Pi.single_apply,ite_mul]

lemma axes_free (p : ℕ) {f : Fin n → Fin m} (hf : Function.Injective f) :
    Independent p (fun i => axis (f i)) := by
  intro c hc i
  simpa [combine,axis,Pi.single_apply,hf.eq_iff,mul_ite] using hc (f i)

lemma combine_comp (A : Fin n → Pt m) (B : Fin k → Pt n) (c : Pt k) :
    combine (fun i => combine A (B i)) c = combine A (combine B c) := by
  ext i
  simp only [combine,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

lemma Independent.comp {A : Fin n → Pt m} {B : Fin k → Pt n}
    (hA : Independent p A) (hB : Independent p B) :
    Independent p (fun i => combine A (B i)) := by
  intro c hc
  rw [combine_comp] at hc
  exact hB _ (hA _ hc)

def elim (a : Pt (n+1)) (i : Fin (n+1)) (j : Fin n) : Pt (n+1) :=
  a i • axis (i.succAbove j) - a (i.succAbove j) • axis i

lemma elim_zero (a : Pt (n+1)) (i : Fin (n+1)) (j : Fin n) :
    pairing (elim a i j) a = 0 := by
  rw [elim,pairing_sub,pairing_smul,pairing_smul,pairing_axis,pairing_axis,mul_comm,sub_self]

lemma elim_free (hp : p.Prime) {a : Pt (n+1)} {i : Fin (n+1)} (hi : ¬ (p:ℤ) ∣ a i) :
    Independent p (elim a i) := by
  intro c hc
  rw [Matches.zero_iff] at hc ⊢
  intro j
  have ht : (p:ℤ) ∣ c j * a i := by
    simpa [combine,elim,axis,Pi.single_apply,mul_ite,Fin.succAbove_ne,Fin.succAbove_right_inj] using hc (i.succAbove j)
  exact ((Int.prime_iff_natAbs_prime.mpr (by simpa using hp) :
    Prime (p:ℤ)).dvd_or_dvd ht).resolve_right hi

theorem drop_row (hp : p.Prime) (e : ℕ) (a : Pt (n+1)) :
    ∃ V : Fin n → Pt (n+1), Independent p V ∧ ∀ j, ((p^e:ℕ):ℤ) ∣ pairing (V j) a := by
  induction e generalizing a with
  | zero =>
    exact ⟨_,axes_free _ (Fin.castLE_injective (Nat.le_succ n)),fun _ => by simp⟩
  | succ e ih =>
    by_cases h : ∀ i, (p:ℤ) ∣ a i
    · choose b hb using h
      obtain ⟨V,hV,hv⟩ := ih b
      refine ⟨V,hV,fun j => ?_⟩
      rw [show a = times p b from funext hb,pairing_comm,pairing_times,pairing_comm,
        pow_succ',Nat.cast_mul]
      exact mul_dvd_mul_left _ (hv j)
    · push Not at h
      obtain ⟨i,hi⟩ := h
      exact ⟨elim a i,elim_free hp hi,fun j => by rw [elim_zero]; exact dvd_zero _⟩

end CY
end FourTerm
