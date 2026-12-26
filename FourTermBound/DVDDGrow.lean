module

public import FourTermBound.DVDDBinary

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DD.Binary
variable {n k l : ℕ} {F : Pt n → ℝ → Prop} {D r : ℝ}
  {S : Finset (Pt n)} {Y : Fin k → Pt n} {ω : Fin k → ℝ}

lemma Free.grow (h : Free F Y ω) (hd : 0 < D) (hp : r * (∏ i, ω i) ≤ D^k)
    (hbound : n ≤ k + l) :
    ∃ (m : ℕ) (Z : Fin m → Pt n) (w : Fin m → ℝ), Free F Z w ∧
      Covers F D Z ∧ r * (∏ i, w i) ≤ D^m := by
  induction l generalizing k with
  | zero =>
    by_cases he : Covers F D Y
    · exact ⟨_,Y,ω,h,he,hp⟩
    unfold Covers at he
    push Not at he
    obtain ⟨x,hx,ho⟩ := he
    have hb := (h.cons hd x hx ho).size
    omega
  | succ l ih =>
    by_cases he : Covers F D Y
    · exact ⟨_,Y,ω,h,he,hp⟩
    unfold Covers at he
    push Not at he
    obtain ⟨x,hx,ho⟩ := he
    apply ih (h.cons hd x hx ho) _ (by omega)
    rw [Fin.prod_univ_succ,pow_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    rw [mul_left_comm, mul_comm D]
    exact mul_le_mul_of_nonneg_right hp hd.le

def Diameter (F : Pt n → ℝ → Prop) (S : Finset (Pt n)) (D : ℝ) :=
  ∀ x ∈ S, ∀ y ∈ S, F (x-y) D

lemma Covers.count (h : Covers F D Y) (hs : Diameter F S D) (hn : S.Nonempty) :
    (S.image bits).card ≤ 2^k := by
  obtain ⟨a,ha⟩ := hn
  let g : Bits k → Bits n := fun c => (∑ i, c i • bits (Y i)) + bits a
  have he : S.image bits ⊆ univ.image g := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp
      (h _ (hs x hx a ha))
    refine mem_image.mpr ⟨c,mem_univ _,?_⟩
    change (∑ i, c i • bits (Y i)) + bits a = bits x
    simp only [Function.comp_apply,bits_sub] at hc
    rw [hc,sub_add_cancel]
  apply ((card_le_card he).trans card_image_le).trans
  simp [Bits,ZMod.card]

end DD.Binary
end FourTerm
