module

public import FourTermBound.DVSeriesDenom

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Series
open DM Cubes.Count
variable {j n l m q L : ℕ} {a b t N S R : ℝ}
variable {ν : Pos j → ℝ} {s t' : Finset (Col j)} {f g : Col j → ℂ}
variable {A D : ℝ} {M : ℕ}

variable {ι : Type} [Fintype ι]

namespace Bundle
variable {P : Bundle ι j} {z x : Words ι j}

open scoped ComplexConjugate

lemma phase_norm (P : Bundle ι j) (x z : Words ι j) : ‖P.phaseAt x z‖ = 1 := by
  simp [phaseAt,osc,norm_prod]

lemma osc_move {u v w : Pos j → ℤ} {d : Pos j → ℕ} {n : Pos j → ℤ}
    (hs : 0 ≤ S) (ht : 0 ≤ t) (hp : ∀ k, 0 < d k)
    (he : ∀ k, S*|d k*point M w k-n k| ≤ A)
    (hq : ∀ k, (d k:ℤ) ∣ u k-v k) (hu : ∀ k, |(u k:ℝ)-v k| ≤ S*t) :
    ‖osc M w u - osc M w v‖ ≤ Fintype.card (Pos j)*(8*A*t) := by
  rw [osc,osc,wave.neg,wave.neg,← map_sub,RCLike.norm_conj]
  change ‖wave (∑ i, point M w i * u i)-wave (∑ i, point M w i * v i)‖ ≤ _
  rw [wave.sum,wave.sum,← card_univ]
  exact product_move (fun _ _ => (wave.norm _).le) (fun _ _ => (wave.norm _).le)
    fun k _ => minor_wave (hp k) (he k) hs ht (hq k) (hu k)

def Motion (P : Bundle ι j) (x : Words ι j) (Q : ℕ) (A : ℝ) : Prop :=
  ∀ u v : Words ι j, ∀ t : ℝ, 0 ≤ t →
    (∀ i k, (Q:ℤ) ∣ u i k-v i k) → (∀ i k, |(u i k:ℝ)-v i k| ≤ P.scale i*t) →
      ‖P.phaseAt x u-P.phaseAt x v‖ ≤ A*t

lemma motion {d : ι → Pos j → ℕ} {n : Words ι j} (hs : ∀ i, 0 ≤ P.scale i)
    (hp : ∀ i k, 0 < d i k)
    (he : ∀ i k, P.scale i*|d i k*point (P.side i) (x i) k-n i k| ≤ A) :
    P.Motion x (∏ i, ∏ k, d i k) (Fintype.card ι*(Fintype.card (Pos j)*(8*A))) := by
  intro u v r hr hd hu
  rw [mul_assoc,mul_assoc,← card_univ (α:=ι)]
  apply product_move (by intro i _; exact (wave.norm _).le) (by intro i _; exact (wave.norm _).le)
  intro i _
  apply osc_move (hs i) hr (hp i) (he i) _ (hu i)
  intro k
  apply dvd_trans _ (hd i k)
  exact_mod_cast (dvd_trans (dvd_prod_of_mem (d i) (mem_univ k))
    (dvd_prod_of_mem (fun t => ∏ l, d t l) (mem_univ i)))

end Bundle
end Series
end Cubes
end FourTerm
