module

public import FourTermBound.DVDFMask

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

def spectrum (n q : ℕ) := (cube n q).image (tone q)

lemma tone_inj (hq : 0 < q) : Set.InjOn (tone (n:=n) q) (cube n q) := by
  intro v hv w hw he
  have hs := orthogonal hq v w
  have hh (z : Pt n) : tone q z v = tone q z w := by
    simp only [tone,CY.pairing_comm v z,CY.pairing_comm w z]
    exact congrFun he z
  simp_rw [hh] at hs
  rw [orthogonal hq,ite_eq_left rfl] at hs
  by_cases hc : rems q w = rems q v
  · exact cube_unique hv hw ((matches_iff _ _ _).mpr hc.symm)
  rw [ite_eq_right hc] at hs
  exact False.elim ((Nat.cast_ne_zero.mpr (pow_ne_zero n hq.ne')) hs)

lemma Harmonic.orthog (h : Harmonic q X) (h' : Harmonic q Y) (hxy : X ≠ Y) :
    coeff (cube n q) X Y = 0 := by
  have H := h.diff h'
  have hd : Harmonic q (fun x => X x * conj (Y x)) :=
    ⟨h.pos,H.unit,H.add,fun x y he => by rw [h.periodic x y he,h'.periodic x y he]⟩
  exact hd.zero (h'.separate hxy)

lemma Harmonic.complete (h : Harmonic q Z) : Z ∈ spectrum n q := by
  by_contra hn
  have hz (v) (hv : v ∈ cube n q) : coeff (cube n q) Z (tone q v) = 0 :=
    h.orthog (tone_harmonic h.pos _) (fun he => hn (mem_image.mpr ⟨_,hv,he.symm⟩))
  have ht := mask_identity h.pos (cube n q) Z 0
  have he : selected (cube n q) q (0 : Pt n) = {0} := by
    have ho : (0 : Pt n) ∈ cube n q := cube_mem.mpr fun _ => by simp [h.pos]
    ext x
    rw [selected,mem_filter,mem_singleton]
    exact ⟨fun hh => cube_unique hh.1 ho ((matches_iff _ _ _).mpr hh.2),
      by rintro rfl; exact ⟨ho,rfl⟩⟩
  rw [sum_eq_zero (fun v hv => by rw [hz v hv,mul_zero]),he,sum_singleton,cube_card] at ht
  have hp := h.pos
  have hne : Z 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [h.unit]; norm_num)
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr (pow_ne_zero n hp.ne'))
    (div_ne_zero hne (Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero n hp.ne'))))) ht.symm

lemma mem_spectrum (hq : 0 < q) : Z ∈ spectrum n q ↔ Harmonic q Z := by
  refine ⟨?_,Harmonic.complete⟩
  intro h
  obtain ⟨v,_,rfl⟩ := mem_image.mp h
  exact tone_harmonic hq _

lemma Harmonic.lift (h : Harmonic q Z) (hd : 0 < d) (hqd : q ∣ d) :
    Harmonic d Z :=
  ⟨hd,h.unit,h.add,fun x y he => h.periodic x y (he.mod hqd)⟩

end DF.Fourier
end FourTerm
