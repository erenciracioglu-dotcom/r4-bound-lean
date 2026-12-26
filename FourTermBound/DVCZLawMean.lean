module

public import FourTermBound.DVCZMatch
public import FourTermBound.DVCZPair

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth Grid
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p : ℝ}
variable {A C U P : Finset G} {m n : ℕ}

variable {x y : G} {z v : Vec m}

variable {η R η' : ℝ} {f : G → ℝ}

lemma sample_mean (Γ : Finset (CharG G)) (K w : ℝ) (f : G → ℝ) :
    (sample Γ K w).mean f = (∑ x, kernel Γ K w x * f x)/volume Γ K w := by
  simp only [Law.mean,sample,div_mul_eq_mul_div,← sum_div]

omit [AddCommGroup G] in
lemma av_eq (f : G → ℝ) : DC.av f = ShiftRoth.avg univ f := rfl

lemma sample_single (hk : 0 ≤ K) (w : ℝ) (hp : size Γ*log (2+p+size Γ+8*K) ≤ p)
    (hc : DC.Compared p R η f) (z : G) :
    (sample Γ K w).mean (fun x => f (x+z)) ≤
      R+η*size (univ : Finset G)/volume Γ K w := by
  have hx := hc.shift z (torus hk w hp)
  have hu : 0 < size (univ : Finset G) := size_pos.mpr univ_nonempty
  rw [av_eq,av_eq,ShiftRoth.avg,ShiftRoth.avg,← mul_div_assoc,div_le_iff₀ hu,
    add_mul,div_mul_cancel₀ _ hu.ne'] at hx
  rw [sample_mean,div_le_iff₀ (volume_pos _ _ _),add_mul,
    div_mul_cancel₀ _ (volume_pos _ _ _).ne']
  simpa only [mul_comm (kernel Γ K w _),volume] using hx

lemma sample_pair (hk : 0 ≤ K) (w : ℝ) (hp : size Γ*log (2+p+size Γ+8*K) ≤ p)
    (hc : DC.Compared p R η f) (z : G) :
    (sample Γ K w).pair.mean (fun x => f (z+x)) ≤
      R+η*size (univ : Finset G)/volume Γ K w := by
  rw [Law.pair_mean,Law.swap _ _ (fun x y => f (z+(x-y)))]
  apply Law.bound
  intro y
  simp_rw [show ∀ x, z+(x-y)=x+(z-y) from fun x => by abel]
  exact sample_single hk w hp hc _

end CZ
end FourTerm
