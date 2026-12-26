module

public import FourTermBound.DVLocalMotion

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
namespace DQ
variable {j s n a d k : ℕ} {D : System j s n a d k}

def Inverse.joint (W : Inverse D) (i : Pt j) (u : Pt s) (v : Pt n) (t : Pt D.m) :=
  Fin.append (W.out i u v t) (W.last i u v t)

end DQ
namespace CY
open DQ
variable {j s n a d k m p e q : ℕ} {D : System j s n a d k}

def embed (A : Fin k → Pt a) (x : Pt a) := Fin.append x (linear A x)

def Contains (q : ℕ) (J : Fin (a+k) → Pt m) (A : Fin k → Pt a) (g : ℕ) :=
  ∀ y, ∃ c, Matches q (linear J c) (embed A (times g y))

lemma contains_full (q : ℕ) (J : Fin (a+k) → Pt m) (A : Fin k → Pt a) :
    Contains q J A q := by
  intro y
  refine ⟨0,?_⟩
  have he : linear J 0 = 0 := by ext; simp [linear]
  rw [he]
  apply Matches.symm
  rw [Matches.zero_iff]
  intro i
  refine Fin.addCases (fun r => ?_) (fun r => ?_) i
  · rw [embed,Fin.append_left,times]
    exact dvd_mul_right _ _
  · rw [embed,Fin.append_right,times_linear,times]
    exact dvd_mul_right _ _

def divisor (p e a h b : ℕ) :=
  (p^e).gcd ((p^e).gcd h ^ (2*a) * p^b)

lemma full_depth (p e a h : ℕ) : divisor p e a h e = p^e :=
  Nat.gcd_eq_left (dvd_mul_left _ _)

def deep (p e h : ℕ) (J : Fin (a+k) → Pt m) (A : Fin k → Pt a) (b : ℕ) :=
  Contains (p^e) J A (divisor p e a h b)

lemma depth_exists (p e h : ℕ) (J : Fin (a+k) → Pt m) (A : Fin k → Pt a) :
    ∃ b, deep p e h J A b :=
  ⟨e,by rw [deep,full_depth]; exact contains_full _ _ _⟩

def depth (p e h : ℕ) (J : Fin (a+k) → Pt m) (A : Fin k → Pt a) :=
  Nat.find (depth_exists p e h J A)

lemma depth_le (p e h : ℕ) (J : Fin (a+k) → Pt m) (A : Fin k → Pt a) :
    depth p e h J A ≤ e := by
  apply Nat.find_min'
  rw [deep,full_depth]
  exact contains_full _ _ _

lemma depth_fail {h b : ℕ} {J : Fin (a+k) → Pt m} {A : Fin k → Pt a}
    (hb : b < depth p e h J A) : ¬ deep p e h J A b :=
  Nat.find_min (depth_exists _ _ _ _ _) hb

lemma solve (p e h : ℕ) (J : Fin (a+k) → Pt m) (A : Fin k → Pt a) :
    Contains (p^e) J A (divisor p e a h (depth p e h J A)) :=
  Nat.find_spec (depth_exists _ _ _ _ _)

/-- The linearization in CY §5. Directions may be chosen to kill the
horizontal changes. J is represented by canonical residues. -/
structure Directions (W : Inverse D) (q m : ℕ) where
  step : Pt m → Pt D.m
  J : Pt D.m → Fin (a+k) → Pt m
  periodic : ∀ t t', Matches q t t' → J t = J t'
  stable : ∀ t c, J (t+step c) = J t
  fixed : ∀ i u v t c, Matches q (W.first i u v (t+step c)) (W.first i u v t)
  change : ∀ i u v t c, Matches q (W.joint i u v (t+step c))
    (W.joint i u v t + linear (J t) c)

end CY
end FourTerm
