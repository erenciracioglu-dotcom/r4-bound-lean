module

public import FourTermBound.DVDDCompleted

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

open Matrix
namespace Volume
variable {W : Fin (J.n+d) → Twin J.n d} {v : Twin J.n d} {i j : Fin (J.n+d)}
  {ω : Vec (J.n+d)} {s : ℝ}

variable {S : Finset (Fin (J.n+d))} {K : ℝ}

def omitted (ω : Vec n) (K : ℝ) : Finset (Fin n) :=
  univ.filter fun i => exp (-K) ≤ ω i

lemma mem_omitted {ω : Vec n} {i : Fin n} :
    i ∈ omitted ω K ↔ exp (-K) ≤ ω i := by simp [omitted]

lemma nested (W : Fin (J.n+d) → Twin J.n d) (ω : Vec (J.n+d)) (h : K ≤ L) :
    plane W (omitted ω L) ≤ plane W (omitted ω K) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact mem_plane _ fun he => hi (mem_omitted.mpr
    ((exp_monotone (neg_le_neg h)).trans (mem_omitted.mp he)))

theorem Family.at_cutoff (h : Family J X W ω) (hk : 0 ≤ K)
    (hc : exp (((J.n+d:ℕ):ℝ)*K)*charge J d ω ≤ exp L)
    (hl : ∀ j, exp (L+K) < J.H j) (hn : ((J.n+d:ℕ):ℝ) ≤ L) :
    ∃ Y, plane Y (omitted ω K) = plane W (omitted ω K) ∧
      Completed J X Y (widths ω (omitted ω K)) (omitted ω K) K L := by
  have hs : ∀ i ∈ omitted ω K, exp (-K) ≤ ω i := fun _ => mem_omitted.mp
  obtain ⟨Y,hy,ha,hb⟩ := h.replace hk hc hl hs
  refine ⟨Y,?_,hy,(charge_bound h hk hs).trans hc,hn,hk,?_,?_⟩
  · apply le_antisymm <;> apply Submodule.span_le.mpr <;> rintro _ ⟨i,hi,rfl⟩
    · rw [ha i hi]
      exact mem_plane _ hi
    rw [← ha i hi]
    exact mem_plane _ hi
  · intro i hi
    rw [widths,ite_eq_right hi]
    exact le_of_not_ge (mt mem_omitted.mpr hi)
  intro i hi
  exact ⟨by simp [widths,hi],hb i hi⟩

end Volume

end DD
end FourTerm
