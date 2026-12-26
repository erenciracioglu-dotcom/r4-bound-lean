module

public import FourTermBound.DVDFConditional
public import FourTermBound.DVPairProportion

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DF.Fourier
variable {α β : Type} {s : Finset α} {Γ : Finset (α → ℂ)} {F G χ ψ : α → ℂ}
  {a b δ r L : ℝ}

open Grid Smoothing DQ
variable {I : Box} {m n q d : ℕ} {V : Progressions n}
  {x y v w : Pt n} {Z X Y : Pt n → ℂ}

variable {Λ : Finset (Pt n → ℂ)} {ε : ℝ}

variable {B : Finset (Pt n)}

variable {M : Finset ℕ}


/-- Distinct characters, even when several moduli generate the same one. -/
def frequencies (n : ℕ) (M : Finset ℕ) :=
  M.biUnion fun q => (cube n q).image (tone q)

structure Moduli (b : ℝ) (M : Finset ℕ) : Prop where
  pos : ∀ q ∈ M, 0 < q
  upto : ∀ q : ℕ, 0 < q → q ≤ DG.level (100*b) → q ∈ M
  bound : ∀ q ∈ M, (q:ℝ) ≤ exp (b^18)

lemma Moduli.cover (h : Moduli b M) (hq : 0 < q) (ht : q ≤ DG.level (100*b)) :
    covers (frequencies n M) q := by
  intro v hv
  exact mem_biUnion.mpr ⟨q,h.upto _ hq ht,mem_image_of_mem _ hv⟩

lemma Moduli.range (h : Moduli b M) (n : ℕ) :
    band (frequencies n M) (b^18) := by
  intro Z hz
  obtain ⟨q,hq,hz⟩ := mem_biUnion.mp hz
  obtain ⟨v,_,rfl⟩ := mem_image.mp hz
  exact ⟨q,h.bound _ hq,tone_harmonic (h.pos _ hq) _⟩

lemma Moduli.size (h : Moduli b M) : (M.card:ℝ) ≤ exp (b^18) := by
  have ht : M ⊆ Icc 1 ⌊exp (b^18)⌋₊ :=
    fun q hq => mem_Icc.mpr ⟨h.pos q hq,Nat.le_floor (h.bound q hq)⟩
  have he : M.card ≤ ⌊exp (b^18)⌋₊ := by simpa using card_le_card ht
  exact (Nat.cast_le.mpr he).trans (Nat.floor_le (exp_pos _).le)

lemma power_step (hb : 100 ≤ b) {i j : ℕ} (h : i < j) : 100*b^i ≤ b^j := by
  have he := mul_le_mul_of_nonneg_right hb (show 0 ≤ b^i by positivity)
  rw [← pow_succ'] at he
  exact he.trans (pow_le_pow_right₀ (by linarith only [hb]) h)

lemma large (hb : 100 ≤ b) {i : ℕ} (hi : 0 < i) : b ≤ b^i :=
  le_self_pow₀ (by linarith only [hb]) hi.ne'

lemma power_count (hb : 100 ≤ b) (hn : (n:ℝ) ≤ b) (hq : (q:ℝ) ≤ exp (b^18)) :
    (q:ℝ)^n ≤ exp (b^19) := by
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hq n).trans
  rw [← exp_nat_mul,exp_le_exp,pow_succ' b 18]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

lemma Moduli.count (h : Moduli b M) (hb : 100 ≤ b) (hn : (n:ℝ) ≤ b) :
    ((frequencies n M).card:ℝ) ≤ exp (b^20) := by
  unfold frequencies
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum (g:=fun _ => exp (b^19)) ?_).trans
  · rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right h.size (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith only [power_step hb (by decide : 18 < 19),power_step hb (by decide : 19 < 20),
      large hb (by decide : 0 < 18),hb]
  intro q hq
  apply (Nat.cast_le.mpr card_image_le).trans
  rw [cube_card,Nat.cast_pow]
  exact power_count hb hn (h.bound q hq)

lemma nonempty_moduli (hb : 100 ≤ b) : Moduli b (Icc 1 (DG.level (100*b))) := by
  refine ⟨fun _ h => (mem_Icc.mp h).1,fun _ h h' => mem_Icc.mpr ⟨h,h'⟩,?_⟩
  intro q hq
  apply (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans
  apply (DG.level_upper (by linarith only [hb] : 100 ≤ 100*b)).trans
  apply exp_monotone
  linarith only [hb,power_step hb (by decide : 1 < 2),power_step hb (by decide : 2 < 18)]

end DF.Fourier
end FourTerm
