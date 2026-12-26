module

public import FourTermBound.DVDDLines
public import FourTermBound.DVDDCoordinates
public import FourTermBound.DVDDAnnihilator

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

namespace Completed
variable (h : Completed J X W ω S K L)
include h

lemma sections (hc : (L+L)+(L+L) ≤ B) : Nonempty (Sections J X (plane W S) B) := by
  obtain ⟨R,hr,he⟩ := h.equations
  have hp : L+L ≤ B := by linarith only [hc,h.nn]
  exact ⟨⟨line W S 0,line W S X,h.line_rat.raise hp,h.line_slow.raise hp,
    h.line_mem _,h.line_mem _,R,fun p ha i =>
      (hr p ha i).trans (exp_monotone hc),he⟩⟩

lemma short : Short J X (plane W S) K := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact Submodule.subset_span ⟨mem_plane _ hi,
    (h.family.tube _).mono (h.kept i hi),h.family.whole _⟩

lemma first_frame (hc : L+L ≤ B) : Nonempty (DD.Coordinates J X (plane W S) (J.n+d) K B) := by
  have hp : L ≤ B := by linarith only [hc,h.nn]
  choose T Y hy using h.family.whole
  obtain ⟨a,ha,hb,he⟩ := h.family.whole.denominator h.family.nonzero
    ((bound h.family.tube).trans h.low)
  refine ⟨⟨fun i => if i ∈ S then 0 else T i,fun i => if i ∈ S then 0 else Y i,
    fun i => min (ω i) (exp (-K)),fun i => lt_min (h.family.pos i) (exp_pos _),
    fun _ => min_le_right _ _,?_,coordinates W,?_,?_,
    a,ha,hb.trans (exp_monotone hc),he⟩⟩
  · intro i
    split
    · have hn := (lt_min (h.family.pos i) (exp_pos (-K))).le
      rw [Tube.lattice]
      exact ⟨fun j => by simp; exact mul_nonneg hn (Nat.cast_nonneg _),
        fun j => by simpa only [map_zero,asReal_zero,sub_self,Pi.zero_apply,abs_zero] using hn⟩
    next hi =>
      rw [← hy,min_eq_left (h.kept i hi)]
      exact h.family.tube _
  · intro z hz
    apply Eq.trans _ (synth_read h.family.nonzero z)
    rw [synth_at]
    apply sum_congr rfl
    intro i _
    split
    next hi => rw [coordinates_zero hz hi,zero_smul,zero_smul]
    rw [← hy]
  intro z s hs hz i
  apply (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans
  apply (read_bound h.family.tube (h.family.pos i) h.family.whole h.family.nonzero hz).trans
  exact mul_le_mul_of_nonneg_right (h.low.trans (exp_monotone hp)) hs

end Completed

end Volume

end DD
end FourTerm
