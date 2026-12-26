module

public import FourTermBound.DVRandomCount

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DQ
namespace Random

variable {q n l a r m : ℕ}

open Grid Smoothing

variable {s j d k : ℕ} (D : System n s j a d k)

def linear (q : ℕ) (col : Fin l → Fin D.m) : Table q n l :=
  fun i t => (D.L i).l (.inl (col t))

def mixed (q : ℕ) (row : Fin r → Fin D.m) (col : Fin l → Fin D.m) : Cube q a r l :=
  fun v i t => (D.P v).hessian (.inl (row i)) (.inl (col t))

def spans (D : System n s j a d k) (q r : ℕ) : Prop :=
  (∃ c : Fin n → Fin D.m, ¬ (q:ℤ) ∣ (D.linearMinor c).det) ∧
  ∀ b : Pt a, ¬ Matches q b 0 → ∃ row col : Fin r → Fin D.m,
    ¬ (q:ℤ) ∣ (D.minor b row col).det

lemma reduce_ne_zero {b : Pt a} (h : ¬ Matches q b 0) :
    (fun t => (b t:ZMod q)) ≠ 0 := by
  intro he
  apply h
  intro t
  rw [Pi.zero_apply,sub_zero]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun he t)

theorem two_tests [Fact q.Prime] (row : Fin r → Fin D.m) (col : Fin l → Fin D.m)
    (h : ¬ deficient (linear D q col)) (e : ¬ weak (mixed D q row col)) :
    spans D q r := by
  constructor
  · let M : Matrix (Fin n) (Fin l) ℤ := Matrix.of fun i t => (D.L i).l (.inl (col t))
    obtain ⟨c,hc⟩ := minor h M (fun _ _ => rfl)
    exact ⟨col ∘ c,hc⟩
  intro b hb
  have hr : ¬ deficient (combination (mixed D q row col) (fun i => (b i:ZMod q))) :=
    fun hm => e ⟨_,reduce_ne_zero hb,hm⟩
  let M : Matrix (Fin r) (Fin l) ℤ :=
    Matrix.of fun i t => ∑ v, b v * (D.P v).hessian (.inl (row i)) (.inl (col t))
  obtain ⟨c,hc⟩ := minor hr M (by
    intro i t
    simp only [M,Matrix.of_apply,Int.cast_sum,Int.cast_mul,combination,mixed])
  exact ⟨row,col ∘ c,hc⟩

end Random
end DQ
end FourTerm
