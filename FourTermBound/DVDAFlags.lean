module

public import FourTermBound.DVFinitePairing

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DG.Derivatives
open Pairing
variable {G : Type} [AddCommGroup G] [Fintype G]
  {C : Pairing G} {f : G → ℂ} {x y z : G × G} {A : Finset (G × G)} {t ε r b : ℝ}

open scoped Pointwise

variable {U S : Finset (G × G)} {k : ℕ}

def bin (x : ℝ) : Fin 65 := ⟨min 64 ⌊(x+1)*32⌋₊,by omega⟩

lemma bin_spec {t : ℝ} (h : |t| ≤ 1) :
    ((bin t).val:ℝ) ≤ (t+1)*32 ∧ (t+1)*32 < ((bin t).val:ℝ)+1 := by
  have hh := abs_le.mp h
  have ha := Nat.floor_le (show 0 ≤ (t+1)*32 by linarith only [hh])
  have he : ⌊(t+1)*32⌋₊ ≤ 64 := by
    exact_mod_cast (show (⌊(t+1)*32⌋₊:ℝ) ≤ 64 by linarith only [ha,hh])
  simp only [bin,min_eq_right he]
  exact ⟨ha,Nat.lt_floor_add_one _⟩

lemma close_bin (ht : |t| ≤ 1) (hr : |r| ≤ 1) (he : bin t = bin r) :
    |t-r| ≤ 1/32 := by
  have ha := bin_spec ht
  rw [he] at ha
  rw [abs_le]
  constructor <;> linarith only [ha,bin_spec hr]

def label (C : Pairing G) (u : G) (x : G × G) :=
  (bin (C.χ x.2 u).re,bin (C.χ x.2 u).im)

omit [Fintype G] in
lemma label_close {u : G} (h : label C u x = label C u y) :
    ‖C.χ x.2 u - C.χ y.2 u‖ ≤ 1/16 := by
  have he (v : G) : |(C.χ v u).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (C.norm _ _)
  have hh (v : G) : |(C.χ v u).im| ≤ 1 := (Complex.abs_im_le_norm _).trans_eq (C.norm _ _)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im]
  exact (add_le_add (close_bin (he x.2) (he y.2) (congrArg Prod.fst h))
    (close_bin (hh x.2) (hh y.2) (congrArg Prod.snd h))).trans_eq (by norm_num)

lemma large_part {α β : Type} [Fintype β] (g : α → β) {S : Finset α} (hs : S.Nonempty) :
    ∃ U ⊆ S, U.Nonempty ∧ (∀ x ∈ U, ∀ y ∈ U, g x = g y) ∧
      S.card ≤ U.card * Fintype.card β := by
  obtain ⟨z,hz,hm⟩ := exists_max_image (S.image g)
    (fun z => (S.filter fun x => g x = z).card) (hs.image _)
  let U := S.filter fun x => g x = z
  have hu (x) (hx : x ∈ U) : g x = z := (mem_filter.mp hx).2
  refine ⟨U,filter_subset _ _,?_,fun p hp q hq => (hu p hp).trans (hu q hq).symm,?_⟩
  · obtain ⟨x,hx,ha⟩ := mem_image.mp hz
    exact ⟨x,mem_filter.mpr ⟨hx,ha⟩⟩
  exact (card_le_mul_card_image_of_maps_to (f:=g) (fun x hx => mem_image_of_mem g hx)
    U.card hm).trans (Nat.mul_le_mul_left U.card (card_le_univ _))

end DG.Derivatives
end FourTerm
