module

public import FourTermBound.DVDDCoordinates

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

open DH DI.Sample
variable {X : Line J.n d} {Z : Pt J.n → ℝ} {φ : Vec d → ℂ}

variable {F : Bi (Twin J.n d)} {U : Submodule ℝ (Twin J.n d)} {C : ℝ}

variable {V : Submodule ℝ (Twin J.n d)} {P : Bi (Twin J.n d)} {s t : ℝ}
  {z w : Twin J.n d}

variable {l : ℕ} {K : ℝ}

namespace Coordinates
variable (E : Coordinates J X U l K L) {C₀ : Fin l → Vec l}

structure Table (P : Bi (Twin J.n d)) (B : ℝ) (q : ℕ) (C₀ : Fin l → Vec l) : Prop where
  pos : 0 < q
  cost : (q:ℝ) ≤ exp (l*(l*B))
  integer : ∀ i j, ∃ k : ℤ, (q:ℝ)*C₀ i j = k
  symm : ∀ i j, C₀ i j = C₀ j i
  error : ∀ i j, |P (E.col i) (E.col j)-C₀ i j| ≤ exp B*E.size i*E.size j

lemma prod_bound (a : Fin l → ℕ) (h : ∀ i, (a i:ℝ) ≤ exp B) :
    ((∏ i, a i : ℕ):ℝ) ≤ exp (l*B) := by
  rw [Nat.cast_prod,mul_comm,show B*(l:ℝ) = ∑ _i : Fin l, B by simp [mul_comm],
    Real.exp_sum]
  exact prod_le_prod₀ (fun i _ => Nat.cast_nonneg (α:=ℝ) (a i)) (fun i _ => h i)

lemma common (h : Entries J X P K B) (hs : Symmetric P) :
    ∃ q C₀, E.Table P B q C₀ := by
  choose a ha hb z hz using (fun i j => h _ _ _ _ _ _ (E.pos i) (E.pos j)
    (E.small i) (E.small j) (E.tube i) (E.tube j))
  let q := ∏ i, ∏ j, a i j
  let C (i j : Fin l) := (z i j:ℝ) / a i j
  have hi (i j) : ∃ k : ℤ, (q:ℝ)*C i j = k := by
    have hd : a i j ∣ q :=
      (dvd_prod_of_mem (a i) (mem_univ j)).trans
        (dvd_prod_of_mem (fun i => ∏ k, a i k) (mem_univ i))
    obtain ⟨r,hr⟩ := hd
    have hp := ha i j
    refine ⟨(r:ℤ)*z i j,?_⟩
    rw [hr]
    unfold C
    push_cast
    field_simp
  refine ⟨q,fun i j => if i ≤ j then C i j else C j i,⟨?_,?_,?_,?_,?_⟩⟩
  · exact prod_pos fun i _ => prod_pos fun j _ => ha i j
  · exact prod_bound _ fun i => prod_bound _ (hb i)
  · intro i j
    split <;> apply hi
  · intro i j
    split_ifs with h₁ h₂ h₂
    · rw [le_antisymm h₁ h₂]
    · rfl
    · rfl
    exact False.elim (h₁ (le_of_not_ge h₂))
  intro i j
  split
  · exact hz i j
  rw [hs,mul_right_comm]
  exact hz j i

end Coordinates

end DD
end FourTerm
