module

public import FourTermBound.DVDK

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


namespace Grid

/-- A common shift for which none of finitely many prescribed endpoints is hit. -/
lemma shift (s : Finset ℝ) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ x ∈ s, Int.fract x < a := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1/2, by norm_num, by norm_num, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨a,ha,hb,h⟩ := ih
    have g := max_lt hb (Int.fract_lt_one x)
    obtain ⟨b,hb',hb''⟩ := exists_between g
    have h' := (le_max_left _ _).trans_lt hb'
    refine ⟨b,ha.trans h',hb'',?_⟩
    intro y hy
    rcases mem_insert.mp hy with he|he
    · exact he ▸ (le_max_right _ _).trans_lt hb'
    · exact (h y he).trans h'

def close (x z w : ℝ) := ∃ i : ℤ, |x-z-i| ≤ w

def center (M : ℕ) (a : ℝ) (j : ℤ) : ℝ := (j+a)/M

def rangeInt (M : ℕ) := Ico (0:ℤ) (M:ℤ)

def hits (M k : ℕ) (a x : ℝ) : Finset ℤ :=
  (rangeInt M).filter fun j => close x (center M a j) ((k:ℝ)/M)

variable {M k : ℕ} {a x : ℝ}

lemma int_near (y : ℝ) (ha : a < 1) (hx : Int.fract y < a) (i : ℤ) :
    |y-a-i| ≤ (k:ℝ) ↔ i ∈ Ico (⌊y⌋ - (k:ℤ)) (⌊y⌋ + (k:ℤ)) := by
  have h₁ : y-a < ⌊y⌋ := by unfold Int.fract at hx; linarith
  have h₂ : (⌊y⌋:ℝ) - 1 < y-a := by linarith only [ha,Int.floor_le y]
  rw [abs_le,mem_Ico]
  constructor
  · rintro ⟨hl,hu⟩
    have h₃ : ⌊y⌋ - (k:ℤ) < i+1 := by
      exact_mod_cast (by linarith : (⌊y⌋:ℝ) - k < i+1)
    have h₄ : i < ⌊y⌋ + (k:ℤ) := by exact_mod_cast (by linarith : (i:ℝ) < ⌊y⌋ + (k:ℝ))
    omega
  · rintro ⟨hl,hu⟩
    have h₃ : (⌊y⌋:ℝ) - k ≤ i := by exact_mod_cast hl
    have h₄ : (i:ℝ) + 1 ≤ (⌊y⌋:ℝ) + k := by exact_mod_cast (show i+1 ≤ ⌊y⌋ + (k:ℤ) by omega)
    constructor <;> linarith

lemma scale_near (hM : 0 < M) (j i : ℤ) :
    |x-center M a j-i| ≤ (k:ℝ)/M ↔
    |M*x-a-((j+(M:ℤ)*i:ℤ):ℝ)| ≤ (k:ℝ) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  rw [le_div_iff₀ hm]
  simp only [center, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  have he : (x-(j+a)/M-i) * M = M*x-a-((j:ℝ)+M*i) := by field_simp; ring
  rw [← he,abs_mul,abs_of_pos hm]

lemma residue_inj (hm : 2*k ≤ M) {t i j : ℤ}
    (hi : i ∈ Ico (t-(k:ℤ)) (t+(k:ℤ))) (hj : j ∈ Ico (t-(k:ℤ)) (t+(k:ℤ)))
    (e : i % M = j % M) : i = j := by
  rw [mem_Ico] at hi hj
  have hh : i ≡ j [ZMOD (M:ℤ)] := e
  obtain ⟨q,hq⟩ := hh.dvd
  rcases lt_trichotomy q 0 with h|h|h
  · have he := mul_le_mul_of_nonneg_left (show q ≤ -1 by omega) (Int.natCast_nonneg M)
    omega
  · simp [h] at hq
    omega
  · have he := mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) (Int.natCast_nonneg M)
    omega

theorem count (hM : 0 < M) (hm : 2*k ≤ M) (ha : a < 1) (hx : Int.fract (M*x) < a) :
    (hits M k a x).card = 2*k := by
  have h : 0 < (M:ℤ) := by omega
  let s := Ico (⌊(M:ℝ)*x⌋ - (k:ℤ)) (⌊(M:ℝ)*x⌋ + (k:ℤ))
  have hs : s.card = 2*k := by rw [Int.card_Ico]; omega
  rw [← hs,eq_comm]
  apply card_bij (fun i _ => i % (M:ℤ))
  · intro i hi
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Int.emod_nonneg i h.ne',Int.emod_lt_of_pos i h⟩,?_⟩
    refine ⟨i/M,?_⟩
    rw [scale_near hM, Int.emod_add_mul_ediv, int_near _ ha hx]
    exact hi
  · exact fun _ hi _ hj e => residue_inj hm hi hj e
  · intro j hj
    obtain ⟨hr,i,hi⟩ := mem_filter.mp hj
    rw [scale_near hM, int_near _ ha hx] at hi
    exact ⟨_,hi,(Int.add_mul_emod_self_left j M i).trans
      (Int.emod_eq_of_lt (mem_Ico.mp hr).1 (mem_Ico.mp hr).2)⟩

end Grid
end FourTerm
