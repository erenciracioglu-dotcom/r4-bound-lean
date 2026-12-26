module

public import FourTermBound.DVCZStop

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p : ℝ}
variable {A C U P : Finset G} {m n : ℕ}

variable {x y : G}

variable {η R η' : ℝ} {f : G → ℝ}

variable {μ : Law G} {t c τ : ℝ}

variable {β D E : ℝ}

variable {F : G → ℝ} {V W B : Finset G}

variable {z s : G}

def Covers (P A V : Finset G) := ∀ x ∈ A, ∀ u ∈ V, x-u ∈ P

def piece (V A : Finset G) (x : G) := V.filter fun u => x+u ∈ A
def density (A : Finset G) (b : ℝ) := size A/b
def localD (V A : Finset G) (x : G) := density (piece V A x) (size V)

omit [Fintype G] in
lemma piece_sub (V A : Finset G) (x : G) : piece V A x ⊆ V := filter_subset _ _

omit [Fintype G] in
lemma piece_mono (h : A ⊆ C) (V : Finset G) (x : G) : piece V A x ⊆ piece V C x :=
  fun _ hu => mem_filter.mpr ⟨(mem_filter.mp hu).1,h (mem_filter.mp hu).2⟩

omit [Fintype G] in
lemma Covers.sub (h : Covers P A V) (h' : C ⊆ A) : Covers P C V :=
  fun _ hx => h _ (h' hx)

omit [Fintype G] [AddCommGroup G] in
lemma density_nn (A : Finset G) (hb : 0 ≤ b) : 0 ≤ density A b :=
  div_nonneg (size_nonneg _) hb

omit [Fintype G] in
lemma local_nn (V A : Finset G) (x : G) : 0 ≤ localD V A x :=
  density_nn _ (size_nonneg _)

omit [Fintype G] in
lemma local_mono (h : A ⊆ C) (V : Finset G) (x : G) : localD V A x ≤ localD V C x :=
  div_le_div_of_nonneg_right (size_mono (piece_mono h V x)) (size_nonneg _)

omit [Fintype G] in
lemma cover_sum (h : Covers P A V) (hu : x ∈ V) (F : G → ℝ) :
    ∑ z ∈ P, (if z+x ∈ A then F (z+x) else 0) = ∑ y ∈ A, F y := by
  rw [← sum_filter]
  apply sum_bij (fun z _ => z+x)
  · exact fun _ hz => (mem_filter.mp hz).2
  · exact fun _ _ _ _ hz => add_right_cancel hz
  · exact fun y hy => ⟨y-x,mem_filter.mpr ⟨h y hy x hu,by simpa⟩,sub_add_cancel y x⟩
  exact fun _ _ => rfl

omit [Fintype G] in
lemma piece_sum (h : Covers P A V) (F : G → G → ℝ) :
    ∑ z ∈ P, ∑ u ∈ piece V A z, F (z+u) u = ∑ u ∈ V, ∑ x ∈ A, F x u := by
  simp only [piece,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun u hu => cover_sum h hu (fun x => F x u)

omit [Fintype G] in
lemma sum_local (h : Covers P A V) (hv : V.Nonempty) :
    ∑ z ∈ P, localD V A z = size A := by
  have he := piece_sum h (fun _ _ => 1)
  simp only [sum_size_mul,mul_one] at he
  simp only [localD,density,← sum_div,he,mul_div_cancel_left₀ _ (size_pos.mpr hv).ne']

omit [Fintype G] in
lemma avg_local (h : Covers P A V) (hv : V.Nonempty) :
    ShiftRoth.avg P (localD V A) = density A (size P) := by
  rw [ShiftRoth.avg,sum_local h hv,density]

end CZ
end FourTerm
