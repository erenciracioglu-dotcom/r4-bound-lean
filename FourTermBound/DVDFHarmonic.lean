module

public import FourTermBound.DVDFGram
public import FourTermBound.DVPairing
public import FourTermBound.DVReindex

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


structure Harmonic (q : ℕ) (Z : Pt n → ℂ) : Prop where
  pos : 0 < q
  unit : ∀ x, ‖Z x‖ = 1
  add : ∀ x y, Z (x+y) = Z x * Z y
  periodic : ∀ x y, Matches q x y → Z x = Z y

def tone (q : ℕ) (v : Pt n) (x : Pt n) := CY.phase q (CY.pairing x v)

lemma tone_harmonic (hq : 0 < q) (v : Pt n) : Harmonic q (tone q v) := by
  refine ⟨hq,fun _ => wave.norm _,?_,fun x y h => CY.phase_mod hq (CY.pairing_mod h v)⟩
  intro x y
  rw [tone,tone,tone,CY.pairing_add,CY.phase,CY.phase,CY.phase,Int.cast_add,add_div,wave.add]

lemma tone_sub (q : ℕ) (v x y : Pt n) :
    tone q v (x-y) = tone q v x * conj (tone q v y) := by
  rw [tone,tone,tone,CY.pairing_sub,CY.phase,CY.phase,CY.phase,Int.cast_sub,sub_div,wave.sub]

lemma Harmonic.diff (h : Harmonic q X) (h' : Harmonic d Y) :
    Harmonic (q*d) (fun x => X x*conj (Y x)) := by
  refine ⟨Nat.mul_pos h.pos h'.pos,?_,?_,?_⟩
  · intro x
    rw [norm_mul,Complex.norm_conj,h.unit,h'.unit,mul_one]
  · intro x y
    rw [h.add,h'.add,map_mul,mul_mul_mul_comm]
  intro x y he
  rw [h.periodic _ _ (he.mod (dvd_mul_right _ _)),h'.periodic _ _ (he.mod (dvd_mul_left _ _))]

lemma Harmonic.separate (h : Harmonic q Y) (he : X ≠ Y) :
    ∃ x, X x*conj (Y x) ≠ 1 := by
  by_contra! bad
  apply he
  funext x
  have ht : conj (Y x) ≠ 0 := norm_ne_zero_iff.mp (by rw [Complex.norm_conj,h.unit]; norm_num)
  apply mul_right_cancel₀ ht
  rw [bad,Complex.mul_conj,Complex.normSq_eq_norm_sq,h.unit]
  simp

lemma Harmonic.shift (h : Harmonic q Z) (t : Pt n) :
    cavg (cube n q) (fun z => Z (z+t)) = cavg (cube n q) Z := by
  let φ (z : Pt n) := rems q (z+t)
  have hφ : Set.InjOn φ (cube n q) := by
    intro a ha b hb he
    exact cube_unique ha hb ((matches_iff q (a+t) (b+t) |>.mpr he).cancel)
  have he : (cube n q).image φ = cube n q :=
    eq_of_subset_of_card_le (image_subset_iff.mpr fun _ _ => rems_mem h.pos _)
      (card_image_of_injOn hφ).ge
  apply (cavg.congr (g:=fun z => Z (φ z)) (fun z _ => h.periodic _ _ (match_rems _ _).symm)).trans
  rw [cavg,cavg,← sum_image hφ,he]

lemma Harmonic.zero (h : Harmonic q Z) (he : ∃ x, Z x ≠ 1) :
    cavg (cube n q) Z = 0 := by
  obtain ⟨x,hx⟩ := he
  have hh := h.shift x
  simp only [h.add,cavg.mul_right] at hh
  exact (mul_eq_zero.mp (by rw [mul_sub,mul_one,hh,sub_self] :
    cavg (cube n q) Z * (Z x-1) = 0)).resolve_right (sub_ne_zero.mpr hx)

end DF.Fourier
end FourTerm
